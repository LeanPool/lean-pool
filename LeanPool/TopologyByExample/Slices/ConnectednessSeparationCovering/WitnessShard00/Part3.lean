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
public import LeanPool.TopologyByExample.Spaces.AlexandroffSquare
public import LeanPool.TopologyByExample.Spaces.AppertSpace
public import LeanPool.TopologyByExample.Spaces.BaireSpace
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart01
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.DuncanSpace
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosNormExtension
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RoyLattice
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
import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard00.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic97 _ _ _ fact1253 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

private theorem fact2301 : Countable (sp35) :=
  propLogic138 _ _ _ Shared02.fact17 fact1249 («conditional_rule.sum-countable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic169 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(PreconnectedSpace (sp35)) :=
  propLogic8 _ _ _ fact2301 fact2302 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : TopologyByExample.ScatteredSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact30 fact1285 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  propLogic8 _ _ _ fact2304 fact2302 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact2305 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic8 _ _ _ fact2304 fact2302 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ParacompactSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact34 fact1890 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(CompactSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic174 _ _ _ _ fact2311 fact2304 fact2312 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic97 _ _ _ fact1871 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic97 _ _ _ fact1874 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic97 _ _ _ fact1876 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic97 _ _ _ fact1880 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(DiscreteTopology (sp35)) :=
  propLogic100 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic100 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact24 fact1307 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : T0Space (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact533 fact1247
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(T1Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact550 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(T2Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact529 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(T25Space (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(RegularSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(NormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact528 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : PreconnectedSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact524 fact1281
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact546 fact1283
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(LocallyConnectedSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1246 fact1288
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact1246 fact1290
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ParacompactSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact523 fact1890
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : TopologyByExample.ScatteredSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact516 fact1285
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(CompactSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic174 _ _ _ _ fact2338 fact2339 fact2340 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic175 _ _ _ _ fact2323 fact2341 fact2330 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp13))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact526 fact1265
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(DiscreteTopology (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact1246 Shared03.fact537 fact1307
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2352 : T0Space (OnePoint (TopologyByExample.Appert)) :=
  propLogic26 _ _ Shared02.fact37 («conditional_rule.one-point-compactification-t0» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : T0Space (sp60) :=
  propLogic137 _ _ _ Shared02.fact37 fact2352 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2354 : T1Space (OnePoint (TopologyByExample.Appert)) :=
  propLogic26 _ _ Shared02.fact2 («conditional_rule.one-point-compactification-t1» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : T1Space (sp60) :=
  propLogic137 _ _ _ Shared02.fact2 fact2354 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2356 : ¬(T2Space (OnePoint (TopologyByExample.Appert))) :=
  propLogic148 _ _ _ Shared02.fact8 («conditional_rule.one-point-compactification-t2» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(T2Space (sp60)) :=
  propLogic93 _ _ _ fact2356 («conditional_rule.sum-t2» (X := (TopologyByExample.Appert)) (Y :=
    (OnePoint (TopologyByExample.Appert))))

private theorem fact2358 : ¬(T25Space (OnePoint (TopologyByExample.Appert))) :=
  propLogic19 _ _ _ Shared02.fact8 («conditional_rule.one-point-compactification-urysohn» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(T25Space (sp60)) :=
  propLogic93 _ _ _ fact2358 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Appert)) (Y
    := (OnePoint (TopologyByExample.Appert))))

private theorem fact2360 : ¬(TopologyByExample.FunctionallyHausdorffSpace (OnePoint
    (TopologyByExample.Appert))) :=
  propLogic0 _ _ fact2358 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic93 _ _ _ fact2360 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2362 : ¬(RegularSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic55 _ _ _ _ Shared02.fact2 Shared02.fact8
    («conditional_rule.one-point-compactification-regular-iff» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(RegularSpace (sp60)) :=
  propLogic93 _ _ _ fact2362 («conditional_rule.sum-regular» (X := (TopologyByExample.Appert)) (Y
    := (OnePoint (TopologyByExample.Appert))))

private theorem fact2364 : ¬(CompletelyRegularSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic55 _ _ _ _ Shared02.fact2 Shared02.fact8
    («conditional_rule.one-point-compactification-completely-regular-iff» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(CompletelyRegularSpace (sp60)) :=
  propLogic93 _ _ _ fact2364 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2366 : ¬(NormalSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic55 _ _ _ _ Shared02.fact2 Shared02.fact8
    («conditional_rule.one-point-compactification-normal» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(NormalSpace (sp60)) :=
  propLogic93 _ _ _ fact2366 («conditional_rule.sum-normal» (X := (TopologyByExample.Appert)) (Y :=
    (OnePoint (TopologyByExample.Appert))))

private theorem fact2368 : ¬(CompletelyNormalSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic0 _ _ fact2366 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(CompletelyNormalSpace (sp60)) :=
  propLogic93 _ _ _ fact2368 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2370 : ¬(PerfectlyNormalSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact2368 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic93 _ _ _ fact2370 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2372 : TopologyByExample.ScatteredSpace (OnePoint (TopologyByExample.Appert)) :=
  propLogic26 _ _ Shared02.fact30 («conditional_rule.one-point-compactification-scattered» (X :=
    (TopologyByExample.Appert)))

private theorem fact2373 : TotallyDisconnectedSpace (OnePoint (TopologyByExample.Appert)) :=
  propLogic41 _ _ _ fact2372 fact2354 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (OnePoint
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : TotallyDisconnectedSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact19 fact2373 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(DiscreteTopology (sp60)) :=
  propLogic68 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(PreconnectedSpace (sp60)) :=
  propLogic38 _ _ _ fact2374 fact2375 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : TopologyByExample.ScatteredSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact30 fact2372 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  propLogic176 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  propLogic8 _ _ _ fact2377 fact2378 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact2379 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic8 _ _ _ fact2377 fact2378 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp60)))

private theorem fact2385 : CompactSpace (OnePoint (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.one-point-compactification-compact» (X :=
    (TopologyByExample.Appert)))

private theorem fact2386 : ParacompactSpace (OnePoint (TopologyByExample.Appert)) :=
  propLogic4 _ _ fact2385 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (OnePoint
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ParacompactSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact34 fact2386 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(CompactSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic174 _ _ _ _ fact2387 fact2377 fact2388 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp60)))

private theorem fact2390 : Countable (OnePoint (TopologyByExample.Appert)) :=
  propLogic26 _ _ Shared02.fact17 («conditional_rule.one-point-compactification-countable» (X :=
    (TopologyByExample.Appert)))

private theorem fact2391 : TopologyByExample.TotallyPathDisconnectedSpace (OnePoint
    (TopologyByExample.Appert)) :=
  propLogic41 _ _ _ fact2390 fact2354 (fun _ _ ↦
    «conditional_rule.countable-t1-implies-totally-path-disconnected» (X := (OnePoint
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TopologyByExample.TotallyPathDisconnectedSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact38 fact2391 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2393 : ¬(TotallySeparatedSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact2356 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (OnePoint
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic93 _ _ _ fact2393 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2395 : ¬(ZeroDimensionalSpace (OnePoint (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact2364 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic93 _ _ _ fact2395 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2399 : TopologyByExample.MetacompactSpace (OnePoint
    (TopologyByExample.Appert)) :=
  propLogic6 _ _ _ fact2390 fact2354 (fun _ _ ↦ «conditional_rule.countable-t1-implies-metacompact»
    (X := (OnePoint (TopologyByExample.Appert))))

private theorem fact2400 : TopologyByExample.CountablyMetacompactSpace (OnePoint
    (TopologyByExample.Appert)) :=
  propLogic3 _ _ fact2399 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (OnePoint (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact24 fact2400 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Appert)) (Y := (OnePoint (TopologyByExample.Appert))))

private theorem fact2402 : ¬(Subsingleton TopologyByExample.Appert) :=
  propLogic1 _ _ Shared02.fact4 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Appert) :=
  propLogic8 _ _ _ Shared02.fact30 fact2402 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Appert) :=
  propLogic0 _ _ Shared02.fact22 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Appert) :=
  propLogic1 _ _ fact2404 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : T0Space (sp54) :=
  propLogic105 _ _ Shared02.fact122 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : T0Space (sp16) :=
  propLogic138 _ _ _ Shared02.fact122 fact2406 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : T1Space (sp54) :=
  propLogic105 _ _ Shared02.fact110 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : T1Space (sp16) :=
  propLogic138 _ _ _ Shared02.fact110 fact2408 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : T2Space (sp54) :=
  propLogic4 _ _ Shared02.fact108 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : T2Space (sp16) :=
  propLogic138 _ _ _ Shared02.fact108 fact2410 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : T25Space (sp54) :=
  propLogic105 _ _ Shared02.fact133 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : T25Space (sp16) :=
  propLogic138 _ _ _ Shared02.fact133 fact2412 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : TopologyByExample.FunctionallyHausdorffSpace (sp54) :=
  propLogic105 _ _ Shared02.fact120 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : TopologyByExample.FunctionallyHausdorffSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact120 fact2414 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : RegularSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact129 fact2160 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : CompletelyRegularSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact112 fact2162 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : NormalSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact109 fact2164 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : CompletelyNormalSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact106 fact2167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : PerfectlyNormalSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact105 fact2166 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

private theorem condition2421 : Nonempty (sp54) := by
  have h5097 : Nonempty (sp54) := inferInstance
  exact h5097

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(PreconnectedSpace (sp16)) :=
  have _h5096 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h5098 : Nonempty (sp54) := condition2421
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  have _h5101 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h5102 : Nonempty (sp54) := condition2421
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic0 _ _ fact2423 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : LocallyConnectedSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact123 fact2172 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic0 _ _ fact2422 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  have _h5119 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact2430 : ¬(Subsingleton (sp54)) :=
  propLogic1 _ _ fact2429 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic48 _ _ _ fact2154 fact2430 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic97 _ _ _ fact2431 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic12 _ _ _ fact2409 fact2432 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  have _h5126 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h5127 : Nonempty (sp54) := condition2421
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(DiscreteTopology (sp16)) :=
  propLogic100 _ _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

private theorem fact2440 : SecondCountableTopology (sp54) :=
  propLogic4 _ _ Shared02.fact116 (fun _ ↦ «conditional_rule.uniform-cone-second-countable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : TopologicalSpace.MetrizableSpace (sp54) :=
  propLogic177 _ _ _ _ fact2160 fact2410 fact2440 (fun _ _ _ ↦
    «conditional_rule.regular-t2-second-countable-implies-metrizable» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : TopologicalSpace.MetrizableSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact104 fact2441 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact115 fact2190 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(CompactSpace (sp16)) :=
  propLogic100 _ _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ParacompactSpace (sp16) :=
  propLogic138 _ _ _ Shared02.fact107 fact2194 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : T0Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact122 fact2406
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : T1Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact110 fact2408
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : T2Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact108 fact2410
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : T25Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact133 fact2412
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : TopologyByExample.FunctionallyHausdorffSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact120 fact2414
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : RegularSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact129 fact2160
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : CompletelyRegularSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact112 fact2162
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : NormalSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact109 fact2164
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : CompletelyNormalSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact106 fact2167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : PerfectlyNormalSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact105 fact2166
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : PreconnectedSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact113 fact2170
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : LocallyConnectedSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact123 fact2172
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact2151 fact2431
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  propLogic12 _ _ _ fact2448 fact2463 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic12 _ _ _ fact2448 fact2463 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(DiscreteTopology (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : TopologicalSpace.MetrizableSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact104 fact2441
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact115 fact2190
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(CompactSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ParacompactSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact2151 Shared02.fact107 fact2194
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact2174 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact2429 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h5218 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(DiscreteTopology (sp54)) :=
  propLogic0 _ _ fact2185 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic9 _ _ _ fact2170 fact2480 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic1 _ _ fact2481 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(ZeroDimensionalSpace (sp54)) :=
  have _h5227 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  have _h5230 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic32 _ _ Shared02.fact103
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : T0Space (sp38) :=
  propLogic178 _ _ Shared02.fact122 Shared02.fact122 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : T1Space (sp38) :=
  propLogic178 _ _ Shared02.fact110 Shared02.fact110 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : T2Space (sp38) :=
  propLogic178 _ _ Shared02.fact108 Shared02.fact108 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : T25Space (sp38) :=
  propLogic178 _ _ Shared02.fact133 Shared02.fact133 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : TopologyByExample.FunctionallyHausdorffSpace (sp38) :=
  propLogic178 _ _ Shared02.fact120 Shared02.fact120 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : RegularSpace (sp38) :=
  propLogic178 _ _ Shared02.fact129 Shared02.fact129 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : CompletelyRegularSpace (sp38) :=
  propLogic178 _ _ Shared02.fact112 Shared02.fact112 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : NormalSpace (sp38) :=
  propLogic178 _ _ Shared02.fact109 Shared02.fact109 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : CompletelyNormalSpace (sp38) :=
  propLogic178 _ _ Shared02.fact106 Shared02.fact106 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : PerfectlyNormalSpace (sp38) :=
  propLogic178 _ _ Shared02.fact105 Shared02.fact105 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(PreconnectedSpace (sp38)) :=
  have _h5255 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h5256 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h5259 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h5260 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact2497 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : LocallyConnectedSpace (sp38) :=
  propLogic178 _ _ Shared02.fact123 Shared02.fact123 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2496 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic8 _ _ _ fact2499 fact2497 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h5275 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h5276 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : TopologyByExample.TotallyPathDisconnectedSpace (sp38) :=
  propLogic178 _ _ Shared02.fact93 Shared02.fact93
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(DiscreteTopology (sp38)) :=
  propLogic179 _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : TopologicalSpace.MetrizableSpace (sp38) :=
  propLogic178 _ _ Shared02.fact104 Shared02.fact104 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic178 _ _ Shared02.fact115 Shared02.fact115 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(CompactSpace (sp38)) :=
  propLogic179 _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ParacompactSpace (sp38) :=
  propLogic178 _ _ Shared02.fact107 Shared02.fact107 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BernsteinPlane.carrier) :=
  propLogic85 _ _ _ _ Shared02.fact108 Shared02.fact123 Shared02.fact97 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : T0Space (sp80) :=
  propLogic137 _ _ _ fact1132 Shared01.fact1119 («conditional_rule.sum-t0» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : T1Space (sp80) :=
  propLogic137 _ _ _ fact1134 Shared01.fact1105 («conditional_rule.sum-t1» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : T2Space (sp80) :=
  propLogic137 _ _ _ fact1136 Shared01.fact1104 («conditional_rule.sum-t2» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : T25Space (sp80) :=
  propLogic137 _ _ _ fact1138 Shared01.fact1123 («conditional_rule.sum-urysohn» (X := (ℕ → ℕ)) (Y
    := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : TopologyByExample.FunctionallyHausdorffSpace (sp80) :=
  propLogic137 _ _ _ fact1140 Shared01.fact1103 («conditional_rule.sum-functionally-hausdorff» (X
    := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : RegularSpace (sp80) :=
  propLogic137 _ _ _ fact1142 Shared01.fact1091 («conditional_rule.sum-regular» (X := (ℕ → ℕ)) (Y
    := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : CompletelyRegularSpace (sp80) :=
  propLogic137 _ _ _ fact1144 Shared01.fact1092 («conditional_rule.sum-completely-regular» (X := (ℕ
    → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : NormalSpace (sp80) :=
  propLogic137 _ _ _ fact1148 Shared01.fact1111 («conditional_rule.sum-normal» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : CompletelyNormalSpace (sp80) :=
  propLogic137 _ _ _ fact1151 Shared01.fact1090 («conditional_rule.sum-completely-normal» (X := (ℕ
    → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : PerfectlyNormalSpace (sp80) :=
  propLogic137 _ _ _ fact1150 Shared01.fact1096 («conditional_rule.sum-perfectly-normal» (X := (ℕ →
    ℕ)) (Y := (unitInterval)))

private theorem condition2527 : Nonempty unitInterval := by
  have h5324 : Nonempty unitInterval := inferInstance
  exact h5324

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(PreconnectedSpace (sp80)) :=
  have _h5323 : Nonempty (ℕ → ℕ) := condition1155
  have _h5325 : Nonempty unitInterval := condition2527
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.PathPreconnectedSpace (sp80)) :=
  have _h5328 : Nonempty (ℕ → ℕ) := condition1155
  have _h5329 : Nonempty unitInterval := condition2527
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologyByExample.ArcConnectedSpace (sp80)) :=
  propLogic0 _ _ fact2529 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(LocallyConnectedSpace (sp80)) :=
  propLogic68 _ _ _ fact1159 («conditional_rule.sum-locally-connected» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(LocallyPathConnectedSpace (sp80)) :=
  propLogic68 _ _ _ fact1161 («conditional_rule.sum-locally-path-connected» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp80)) :=
  propLogic68 _ _ _ fact1163 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.BiconnectedSpace (sp80)) :=
  propLogic0 _ _ fact2528 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp80)) :=
  propLogic93 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ →
    ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.HasDispersionPoint (sp80)) :=
  propLogic12 _ _ _ fact2518 fact2535 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologyByExample.StronglyConnectedSpace (sp80)) :=
  have _h5346 : Nonempty (ℕ → ℕ) := condition1155
  have _h5347 : Nonempty unitInterval := condition2527
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TotallyDisconnectedSpace (sp80)) :=
  propLogic93 _ _ _ Shared01.fact1120 («conditional_rule.sum-totally-disconnected» (X := (ℕ → ℕ))
    (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TotallySeparatedSpace (sp80)) :=
  propLogic93 _ _ _ Shared01.fact1122 («conditional_rule.sum-totally-separated» (X := (ℕ → ℕ)) (Y
    := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(ZeroDimensionalSpace (sp80)) :=
  propLogic93 _ _ _ Shared01.fact1124 («conditional_rule.sum-zero-dimensional» (X := (ℕ → ℕ)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(TopologyByExample.ScatteredSpace (sp80)) :=
  propLogic68 _ _ _ fact1172 («conditional_rule.sum-scattered» (X := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(DiscreteTopology (sp80)) :=
  propLogic68 _ _ _ fact1174 («conditional_rule.sum-discrete» (X := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : TopologicalSpace.MetrizableSpace (sp80) :=
  propLogic137 _ _ _ fact1146 Shared01.fact1086 («conditional_rule.sum-metrizable» (X := (ℕ → ℕ))
    (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact248 («conditional_rule.countable-power-completely-metrizable» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : TopologicalSpace.IsCompletelyMetrizableSpace (sp80) :=
  propLogic137 _ _ _ fact2544 Shared01.fact1088 («conditional_rule.sum-completely-metrizable» (X :=
    (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : TopologyByExample.CountablyMetacompactSpace (sp80) :=
  propLogic137 _ _ _ fact1179 Shared01.fact1098 («conditional_rule.sum-countably-metacompact» (X :=
    (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(CompactSpace (sp80)) :=
  propLogic68 _ _ _ fact1181 («conditional_rule.sum-compact» (X := (ℕ → ℕ)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ParacompactSpace (sp80) :=
  propLogic137 _ _ _ fact1147 Shared01.fact1112 («conditional_rule.sum-paracompact» (X := (ℕ → ℕ))
    (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : T0Space (sp68) :=
  propLogic137 _ _ _ fact1132 Shared02.fact1055 («conditional_rule.sum-t0» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : T1Space (sp68) :=
  propLogic137 _ _ _ fact1134 Shared02.fact1038 («conditional_rule.sum-t1» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : T2Space (sp68) :=
  propLogic137 _ _ _ fact1136 Shared02.fact1046 («conditional_rule.sum-t2» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : T25Space (sp68) :=
  propLogic137 _ _ _ fact1138 Shared02.fact1057 («conditional_rule.sum-urysohn» (X := (ℕ → ℕ)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : TopologyByExample.FunctionallyHausdorffSpace (sp68) :=
  propLogic137 _ _ _ fact1140 Shared02.fact1036 («conditional_rule.sum-functionally-hausdorff» (X
    := (ℕ → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : RegularSpace (sp68) :=
  propLogic137 _ _ _ fact1142 Shared02.fact1027 («conditional_rule.sum-regular» (X := (ℕ → ℕ)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : CompletelyRegularSpace (sp68) :=
  propLogic137 _ _ _ fact1144 Shared02.fact1028 («conditional_rule.sum-completely-regular» (X := (ℕ
    → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : NormalSpace (sp68) :=
  propLogic137 _ _ _ fact1148 Shared02.fact1047 («conditional_rule.sum-normal» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : CompletelyNormalSpace (sp68) :=
  propLogic137 _ _ _ fact1151 Shared02.fact1026 («conditional_rule.sum-completely-normal» (X := (ℕ
    → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : PerfectlyNormalSpace (sp68) :=
  propLogic137 _ _ _ fact1150 Shared02.fact1025 («conditional_rule.sum-perfectly-normal» (X := (ℕ →
    ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(PreconnectedSpace (sp68)) :=
  have _h5392 : Nonempty (ℕ → ℕ) := condition1155
  have _h5393 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition750
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h5396 : Nonempty (ℕ → ℕ) := condition1155
  have _h5397 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition750
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact2560 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic68 _ _ _ fact1159 («conditional_rule.sum-locally-connected» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic68 _ _ _ fact1161 («conditional_rule.sum-locally-path-connected» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic68 _ _ _ fact1163 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic0 _ _ fact2559 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp68)))

private theorem fact2566 : ¬(TopologyByExample.HasCountableDispersionSet (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1041 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℕ
    → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact2566 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h5414 : Nonempty (ℕ → ℕ) := condition1155
  have _h5415 : Nonempty TopologyByExample.PseudoArcConstruction.Space := condition750
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : TopologyByExample.TotallyPathDisconnectedSpace (sp68) :=
  propLogic137 _ _ _ fact1547 Shared02.fact1037 («conditional_rule.sum-totally-path-disconnected»
    (X := (ℕ → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1051 («conditional_rule.sum-totally-disconnected» (X := (ℕ → ℕ))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1056 («conditional_rule.sum-totally-separated» (X := (ℕ → ℕ)) (Y
    := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1058 («conditional_rule.sum-zero-dimensional» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic68 _ _ _ fact1172 («conditional_rule.sum-scattered» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(DiscreteTopology (sp68)) :=
  propLogic68 _ _ _ fact1174 («conditional_rule.sum-discrete» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : TopologicalSpace.MetrizableSpace (sp68) :=
  propLogic137 _ _ _ fact1146 Shared02.fact1022 («conditional_rule.sum-metrizable» (X := (ℕ → ℕ))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : TopologicalSpace.IsCompletelyMetrizableSpace (sp68) :=
  propLogic137 _ _ _ fact2544 Shared02.fact1024 («conditional_rule.sum-completely-metrizable» (X :=
    (ℕ → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic137 _ _ _ fact1179 Shared02.fact1031 («conditional_rule.sum-countably-metacompact» (X :=
    (ℕ → ℕ)) (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(CompactSpace (sp68)) :=
  propLogic68 _ _ _ fact1181 («conditional_rule.sum-compact» (X := (ℕ → ℕ)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ParacompactSpace (sp68) :=
  propLogic137 _ _ _ fact1147 Shared02.fact1048 («conditional_rule.sum-paracompact» (X := (ℕ → ℕ))
    (Y := (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(PreconnectedSpace (ℕ → ℕ)) :=
  propLogic13 _ _ Shared03.fact684 («conditional_rule.countable-power-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TopologyByExample.PathPreconnectedSpace (ℕ → ℕ)) :=
  propLogic13 _ _ Shared03.fact701 («conditional_rule.countable-power-path-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(TopologyByExample.ArcConnectedSpace (ℕ → ℕ)) :=
  propLogic0 _ _ fact2581 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X := (ℕ
    → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(TopologyByExample.BiconnectedSpace (ℕ → ℕ)) :=
  propLogic0 _ _ fact2580 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (ℕ → ℕ)))

private theorem fact2584 : TopologyByExample.AdmitsTopologicalGroupStructure ℕ :=
    TopologyByExample.PolishSpaces.nat_admitsTopologicalGroupStructure

private theorem fact2585 : TopologyByExample.BihomogeneousSpace ℕ :=
  propLogic4 _ _ fact2584 (fun _ ↦
    «conditional_rule.admits-topological-group-structure-implies-bihomogeneous» (X := (ℕ)))

private theorem fact2586 : TopologyByExample.HomogeneousSpace ℕ :=
  propLogic4 _ _ fact2585 (fun _ ↦ «conditional_rule.bihomogeneous-implies-homogeneous» (X := (ℕ)))

private theorem fact2587 : TopologyByExample.HomogeneousSpace (ℕ → ℕ) :=
  propLogic4 _ _ fact2586 (fun _ ↦ «conditional_rule.countable-power-homogeneous» (X := (ℕ)))

private theorem fact2588 : ¬(TopologyByExample.CompactOpenHomeoGroup (ℕ → ℕ)) :=
    TopologyByExample.HomeoGroups.baire_not_compactOpenHomeoGroup

private theorem fact2589 : ¬(Subsingleton (ℕ → ℕ)) :=
  propLogic1 _ _ fact2588 (fun _ ↦ «conditional_rule.subsingleton-implies-compact-open-homeo-group»
    (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(TopologyByExample.HasDispersionPoint (ℕ → ℕ)) :=
  propLogic180 _ _ _ _ fact2587 fact1134 fact2589 (fun _ _ _ ↦
    «conditional_rule.homogeneous-has-dispersion-point-t1-implies-subsingleton» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TopologyByExample.StronglyConnectedSpace (ℕ → ℕ)) :=
  propLogic13 _ _ Shared03.fact707 («conditional_rule.countable-power-strongly-connected» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : TotallySeparatedSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact275 («conditional_rule.countable-power-totally-separated» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ZeroDimensionalSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared03.fact678 («conditional_rule.countable-power-zero-dimensional» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(T0Space (sp47)) :=
  propLogic47 _ _ Shared01.fact18 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(T0Space (sp17)) :=
  propLogic97 _ _ _ fact2594 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(T1Space (sp47)) :=
  propLogic1 _ _ fact2594 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(T1Space (sp17)) :=
  propLogic97 _ _ _ fact2596 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(T2Space (sp47)) :=
  propLogic1 _ _ fact2596 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(T2Space (sp17)) :=
  propLogic97 _ _ _ fact2598 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(T25Space (sp47)) :=
  propLogic1 _ _ fact2598 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(T25Space (sp17)) :=
  propLogic97 _ _ _ fact2600 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic0 _ _ fact2600 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic97 _ _ _ fact2602 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : RegularSpace (sp47) :=
  propLogic81 _ _ _ Shared01.fact18 fact1823 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : RegularSpace (sp17) :=
  propLogic138 _ _ _ fact1823 fact2604 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : CompletelyRegularSpace (sp47) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact8
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : CompletelyRegularSpace (sp17) :=
  propLogic138 _ _ _ Shared01.fact8 fact2606 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : NormalSpace (sp47) :=
  propLogic81 _ _ _ Shared01.fact18 Shared01.fact23
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : NormalSpace (sp17) :=
  propLogic138 _ _ _ Shared01.fact23 fact2608 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact5 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact19 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

private theorem condition2612 : Nonempty (sp47) := by
  have h5501 : Nonempty (sp47) := inferInstance
  exact h5501

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(PreconnectedSpace (sp17)) :=
  have _h5500 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h5502 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.AlexandroffSquare))
    (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  have _h5505 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h5506 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic0 _ _ fact2614 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(LocallyConnectedSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact14 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact21 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact22 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic0 _ _ fact2613 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact2619 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  have _h5521 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h5522 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact31 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact30 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact32 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact34 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact27 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(DiscreteTopology (sp17)) :=
  propLogic100 _ _ _ Shared01.fact15 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact3 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic100 _ _ _ Shared01.fact4 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact13
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic138 _ _ _ Shared01.fact13 fact2630 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : CompactSpace (sp47) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact1
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : CompactSpace (sp17) :=
  propLogic138 _ _ _ Shared01.fact1 fact2632 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ParacompactSpace (sp47) :=
  propLogic81 _ _ _ Shared01.fact18 Shared01.fact24
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ParacompactSpace (sp17) :=
  propLogic138 _ _ _ Shared01.fact24 fact2634 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : T0Space (sp45) :=
  propLogic178 _ _ Shared01.fact29 Shared01.fact29 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : T1Space (sp45) :=
  propLogic178 _ _ Shared01.fact16 Shared01.fact16 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : T2Space (sp45) :=
  propLogic178 _ _ Shared01.fact6 Shared01.fact6 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : T25Space TopologyByExample.AlexandroffSquare :=
  propLogic36 _ _ _ Shared01.fact29 fact1823 (fun _ _ ↦
    «conditional_rule.t0-regular-implies-urysohn» (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : T25Space (sp45) :=
  propLogic178 _ _ fact2639 fact2639 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.AlexandroffSquare :=
  propLogic6 _ _ _ Shared01.fact8 Shared01.fact29 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : TopologyByExample.FunctionallyHausdorffSpace (sp45) :=
  propLogic178 _ _ fact2641 fact2641 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : RegularSpace (sp45) :=
  propLogic178 _ _ fact1823 fact1823 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : CompletelyRegularSpace (sp45) :=
  propLogic178 _ _ Shared01.fact8 Shared01.fact8 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : NormalSpace (sp45) :=
  propLogic178 _ _ Shared01.fact23 Shared01.fact23 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact5 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact19 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(PreconnectedSpace (sp45)) :=
  have _h5577 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h5578 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.AlexandroffSquare))
    (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h5581 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h5582 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact2649 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(LocallyConnectedSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact14 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact21 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact22 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact2648 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact31 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic12 _ _ _ fact2637 fact2655 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h5599 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h5600 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact30 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact32 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact34 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact27 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : ¬(DiscreteTopology (sp45)) :=
  propLogic179 _ _ Shared01.fact15 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact3 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic179 _ _ Shared01.fact4 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic178 _ _ Shared01.fact13 Shared01.fact13 («conditional_rule.sum-countably-metacompact» (X
    := (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : CompactSpace (sp45) :=
  propLogic178 _ _ Shared01.fact1 Shared01.fact1 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : ParacompactSpace (sp45) :=
  propLogic178 _ _ Shared01.fact24 Shared01.fact24 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : T0Space (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact162 fact1247
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(T1Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1246 fact1254 («conditional_rule.wedge-t1» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(T2Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1246 fact1261 («conditional_rule.wedge-t2» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(T25Space (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1246 fact1263 («conditional_rule.wedge-urysohn» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact1246 fact1268
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(RegularSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1246 fact1273 («conditional_rule.wedge-regular» (X :=
    (OnePoint TopologyByExample.LongRay)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic122 _ _ _ _ _ Shared03.fact337 fact1246 fact1275
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : NormalSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact1246 Shared03.fact363 fact1250
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : CompletelyNormalSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1246 Shared03.fact344 fact1278
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact143
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : PreconnectedSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1246 Shared03.fact351 fact1281
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared03.fact338
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact1246 Shared03.fact339
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic125 _ _ _ _ _ Shared03.fact337 fact1246 fact1288
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared03.fact361
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact177
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : CompactSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact141 fact1256
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact186
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic181 _ _ _ _ fact2684 fact2675 fact2685 (fun _ _ _ ↦
    «conditional_rule.compact-normal-biconnected-implies-strongly-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact2686 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact173
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint TopologyByExample.LongRay))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact189
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact191
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact195
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact184
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(DiscreteTopology (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact159
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic124 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact144
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic150 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact145
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic121 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact158 fact1307
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.LongRay)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ParacompactSpace (sp12) :=
  propLogic123 _ _ _ _ _ Shared03.fact337 fact1246 Shared00.fact181 fact1890
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.LongRay)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2698 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic4 _ _ Shared01.fact18 (fun _ ↦ «conditional_rule.closed-extension-has-closed-point» (X
    := (TopologyByExample.AlexandroffSquare)))

private theorem fact2699 : T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic14 _ _ Shared01.fact29 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : T0Space (sp9) :=
  propLogic151 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact29 fact2699
    («conditional_rule.wedge-t0» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2701 : ¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) :=
  have _h5690 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(T1Space (sp9)) :=
  propLogic154 _ _ _ _ _ Shared01.fact18 fact2698 fact2701 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

private theorem fact2703 : ¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) :=
  have _h5695 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(T2Space (sp9)) :=
  propLogic154 _ _ _ _ _ Shared01.fact18 fact2698 fact2703 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

private theorem fact2705 : ¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic1 _ _ fact2703 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(T25Space (sp9)) :=
  propLogic154 _ _ _ _ _ Shared01.fact18 fact2698 fact2705 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

private theorem fact2707 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))) :=
  propLogic0 _ _ fact2705 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic155 _ _ _ _ _ Shared01.fact18 fact2698 fact2707
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.AlexandroffSquare))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2709 : ¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) :=
  have _h5708 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(RegularSpace (sp9)) :=
  propLogic154 _ _ _ _ _ Shared01.fact18 fact2698 fact2709 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

private theorem fact2711 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic0 _ _ fact2709 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic155 _ _ _ _ _ Shared01.fact18 fact2698 fact2711
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2713 : PreirreducibleSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

private theorem fact2714 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare)) :=
  propLogic4 _ _ fact2713 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2715 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))) :=
  propLogic13 _ _ Shared01.fact33 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

private theorem fact2716 : ¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) :=
  propLogic8 _ _ _ fact2714 fact2715 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(NormalSpace (sp9)) :=
  propLogic154 _ _ _ _ _ Shared01.fact18 fact2698 fact2716 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic156 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact5
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact19
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2720 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare)) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

private theorem fact2721 : PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic3 _ _ fact2720 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : PreconnectedSpace (sp9) :=
  propLogic152 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact10 fact2721
    («conditional_rule.wedge-connected» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic151 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact9 fact2720
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2724 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))) :=
  have _h5739 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic155 _ _ _ _ _ Shared01.fact18 fact2698 fact2724 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(LocallyConnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact14
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(LocallyPathConnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact21
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.AlexandroffSquare))
    (Y := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact22
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.AlexandroffSquare)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact28
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic8 _ _ _ fact2723 fact2729 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp9)))

private theorem fact2731 : ¬(TopologyByExample.UltraconnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact33
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic141 _ _ _ _ fact2723 fact2727 fact2731 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp9)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact31
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact30
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.AlexandroffSquare)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact27
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : ¬(DiscreteTopology (sp9)) :=
  propLogic156 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact15
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic153 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact3
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic156 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact4
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.AlexandroffSquare)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2741 : CountablyCompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic14 _ _ Shared01.fact11 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.AlexandroffSquare)))

private theorem fact2742 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare)) :=
  propLogic4 _ _ fact2741 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2743 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare)) :=
  propLogic3 _ _ fact2742 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic152 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact13 fact2743
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.AlexandroffSquare)) (Y
    := (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2745 : CompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic14 _ _ Shared01.fact1 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : CompactSpace (sp9) :=
  propLogic152 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact1 fact2745
    («conditional_rule.wedge-compact» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

private theorem fact2747 : ParacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)) :=
  propLogic4 _ _ fact2745 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ParacompactSpace (sp9) :=
  propLogic151 _ _ _ _ _ Shared01.fact18 fact2698 Shared01.fact24 fact2747
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.AlexandroffSquare)) (Y :=
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ¬(T0Space (sp48)) :=
  propLogic47 _ _ Shared01.fact18 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : ¬(T1Space (sp48)) :=
  propLogic1 _ _ fact2749 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic81 _ _ _ Shared01.fact18 Shared01.fact9
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic24 _ _ Shared01.fact18 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(T2Space (sp48)) :=
  propLogic10 _ _ _ fact2751 fact2752 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : ¬(T25Space (sp48)) :=
  propLogic1 _ _ fact2753 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic0 _ _ fact2754 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : RegularSpace (sp48) :=
  propLogic81 _ _ _ Shared01.fact18 fact1823 («conditional_rule.indiscrete-tail-blowup-regular» (X
    := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : CompletelyRegularSpace (sp48) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact8
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : NormalSpace (sp48) :=
  propLogic81 _ _ _ Shared01.fact18 Shared01.fact23
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic120 _ _ _ Shared01.fact18 Shared01.fact5
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic84 _ _ _ Shared01.fact18 Shared01.fact19
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : PreconnectedSpace (sp48) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact10
    («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(LocallyConnectedSpace (sp48)) :=
  propLogic84 _ _ _ Shared01.fact18 Shared01.fact14
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic84 _ _ _ Shared01.fact18 Shared01.fact21
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact18
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic24 _ _ Shared01.fact18 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact2765 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact18 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected»
    (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact18
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic0 _ _ fact2768 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact2753 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : ¬(ZeroDimensionalSpace (sp48)) :=
  propLogic47 _ _ Shared01.fact18 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic0 _ _ fact2749 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact2762 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic0 _ _ fact2760 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic0 _ _ fact2774 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact13
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : CompactSpace (sp48) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact1
    («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : ParacompactSpace (sp48) :=
  propLogic81 _ _ _ Shared01.fact18 Shared01.fact24
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : ¬(T0Space (sp29)) :=
  propLogic47 _ _ fact1246 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : ¬(T1Space (sp29)) :=
  propLogic1 _ _ fact2779 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp29)))

private theorem fact2781 : WeaklyLocallyCompactSpace (sp29) :=
  propLogic45 _ _ _ fact1246 fact1270
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(RegularSpace (sp29)) :=
  propLogic46 _ _ _ fact1246 fact1273 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : ¬(T2Space (sp29)) :=
  propLogic39 _ _ _ fact2781 fact2782 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(T25Space (sp29)) :=
  propLogic1 _ _ fact2783 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic0 _ _ fact2784 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic44 _ _ _ fact1246 fact1275 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : NormalSpace (sp29) :=
  propLogic45 _ _ _ fact1246 fact1250 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : CompletelyNormalSpace (sp29) :=
  propLogic43 _ _ _ fact1246 fact1278 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic46 _ _ _ fact1246 fact1253 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : PreconnectedSpace (sp29) :=
  propLogic43 _ _ _ fact1246 fact1281 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic45 _ _ _ fact1246 fact1283 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic44 _ _ _ fact1246 fact1286 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : ¬(LocallyConnectedSpace (sp29)) :=
  propLogic46 _ _ _ fact1246 fact1288 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic46 _ _ _ fact1246 fact1290
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic47 _ _ fact1246 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic24 _ _ fact1246 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact2796 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic47 _ _ fact1246 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic47 _ _ fact1246 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic0 _ _ fact2799 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic1 _ _ fact2783 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic47 _ _ fact1246 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2803 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic0 _ _ fact2779 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(DiscreteTopology (sp29)) :=
  propLogic0 _ _ fact2793 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic0 _ _ fact2782 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic0 _ _ fact2805 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic43 _ _ _ fact1246 fact1307
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : CompactSpace (sp29) :=
  propLogic43 _ _ _ fact1246 fact1256 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : ParacompactSpace (sp29) :=
  propLogic45 _ _ _ fact1246 fact1890 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic120 _ _ _ Shared01.fact18 Shared01.fact5
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic84 _ _ _ Shared01.fact18 Shared01.fact19
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : PreconnectedSpace (sp47) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact10
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : TopologyByExample.PathPreconnectedSpace (sp47) :=
  propLogic81 _ _ _ Shared01.fact18 Shared01.fact9
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2814 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic61 _ _ _ Shared01.fact18 Shared01.fact0
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : ¬(LocallyConnectedSpace (sp47)) :=
  propLogic84 _ _ _ Shared01.fact18 Shared01.fact14
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic84 _ _ _ Shared01.fact18 Shared01.fact21
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact18
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic24 _ _ Shared01.fact18 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2819 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact2818 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact18 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact18
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact2821 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact2822 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ Shared01.fact18 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ fact2594 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact2815 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact2811 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic0 _ _ fact2827 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.AlexandroffSquare) :=
  propLogic66 _ _ _ Shared01.fact0 Shared01.fact26 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.AlexandroffSquare) :=
  propLogic1 _ _ fact2829 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : ¬(T0Space (sp22)) :=
  propLogic13 _ _ fact2594 («conditional_rule.open-extension-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : ¬(T1Space (sp22)) :=
  have _h5955 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2833 : ¬(T2Space (sp22)) :=
  have _h5958 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : ¬(T25Space (sp22)) :=
  have _h5961 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2835 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  have _h5964 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : ¬(RegularSpace (sp22)) :=
  have _h5967 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : ¬(CompletelyRegularSpace (sp22)) :=
  have _h5970 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : NormalSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic13 _ _ fact2810 («conditional_rule.open-extension-completely-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : ¬(PerfectlyNormalSpace (sp22)) :=
  have _h5977 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : PreconnectedSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2842 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : TopologyByExample.ArcConnectedSpace (sp22) :=
  propLogic91 _ _ _ fact2814 fact2821
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic13 _ _ fact2815 («conditional_rule.open-extension-locally-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic13 _ _ fact2816 («conditional_rule.open-extension-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2846 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic129 _ _ _ fact2817 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2847 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic182 _ _ _ fact2812 fact2818 («conditional_rule.open-extension-biconnected-reflection» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2848 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic62 _ _ fact2822 («conditional_rule.open-extension-dispersion-point» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2849 : TopologyByExample.StronglyConnectedSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2850 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  have _h5998 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2851 : ¬(TotallyDisconnectedSpace (sp22)) :=
  have _h6001 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : ¬(TotallySeparatedSpace (sp22)) :=
  have _h6004 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : ¬(ZeroDimensionalSpace (sp22)) :=
  have _h6007 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic13 _ _ fact2825 («conditional_rule.open-extension-scattered» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2855 : ¬(DiscreteTopology (sp22)) :=
  have _h6012 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  have _h6015 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2857 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  have _h6018 : Nonempty (sp47) := condition2612
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (sp47)))

private theorem fact2858 : TopologyByExample.CountablyParacompactSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2859 : TopologyByExample.CountablyMetacompactSpace (sp22) :=
  propLogic3 _ _ fact2858 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : CompactSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : ParacompactSpace (sp22) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : T0Space (sp57) :=
  propLogic14 _ _ Shared01.fact29 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : ¬(T1Space (sp57)) :=
  have _h6031 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : ¬(T2Space (sp57)) :=
  have _h6034 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : ¬(T25Space (sp57)) :=
  have _h6037 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  have _h6040 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2867 : ¬(RegularSpace (sp57)) :=
  have _h6043 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : ¬(CompletelyRegularSpace (sp57)) :=
  have _h6046 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : NormalSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : ¬(CompletelyNormalSpace (sp57)) :=
  propLogic13 _ _ Shared01.fact5 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : ¬(PerfectlyNormalSpace (sp57)) :=
  have _h6053 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2872 : PreconnectedSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2873 : TopologyByExample.PathPreconnectedSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2874 : TopologyByExample.ArcConnectedSpace (sp57) :=
  propLogic91 _ _ _ Shared01.fact0 Shared01.fact31
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : ¬(LocallyConnectedSpace (sp57)) :=
  propLogic13 _ _ Shared01.fact14 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2876 : ¬(LocallyPathConnectedSpace (sp57)) :=
  propLogic13 _ _ Shared01.fact21 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2877 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic129 _ _ _ Shared01.fact22 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2878 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic182 _ _ _ Shared01.fact10 fact2829
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2879 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic62 _ _ Shared01.fact30 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2880 : TopologyByExample.StronglyConnectedSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2881 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  have _h6074 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2882 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h6077 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2883 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h6080 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2884 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h6083 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2885 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic13 _ _ Shared01.fact27 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2886 : ¬(DiscreteTopology (sp57)) :=
  have _h6088 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2887 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  have _h6091 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2888 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h6094 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)))

private theorem fact2889 : TopologyByExample.CountablyParacompactSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2890 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic3 _ _ fact2889 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2891 : CompactSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2892 : ParacompactSpace (sp57) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2893 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic182 _ _ _ Shared02.fact113 fact2516
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2894 : TopologyByExample.StronglyConnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2895 : CompactSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2896 : T0Space (sp32) :=
  propLogic14 _ _ fact1247 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2897 : Countable (sp32) :=
  propLogic14 _ _ fact1249 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2898 : NormalSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

private theorem fact2899 : CountablyCompactSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-countably-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2900 : ¬(FirstCountableTopology (sp32)) :=
  propLogic13 _ _ fact1252 («conditional_rule.open-extension-first-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2901 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic9 _ _ _ fact2899 fact2900 (fun _ _ ↦
    «conditional_rule.countably-compact-perfectly-normal-implies-first-countable» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2902 : ¬(T1Space (sp32)) :=
  propLogic106 _ _ _ _ fact2897 fact2898 fact2901 (fun _ _ _ ↦
    «conditional_rule.countable-t1-normal-implies-perfectly-normal» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2903 : CompactSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

private theorem fact2904 : TopologyByExample.HereditarilyParacompactSpace (sp32) :=
  propLogic18 _ _ fact1259 («conditional_rule.open-extension-hereditarily-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2905 : ¬(FrechetUrysohnSpace (sp32)) :=
  propLogic32 _ _ fact1260 («conditional_rule.open-extension-frechet-urysohn-reflects» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2906 : ¬(T2Space (sp32)) :=
  propLogic171 _ _ _ _ fact2903 fact2904 fact2905 (fun _ _ _ ↦
    «conditional_rule.compact-t2-hereditarily-paracompact-implies-frechet-urysohn» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2907 : ¬(T25Space (sp32)) :=
  propLogic1 _ _ fact2906 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2908 : TopologyByExample.StronglyConnectedSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2909 : ¬(Finite (sp32)) :=
  propLogic13 _ _ fact1266 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2910 : ¬(Subsingleton (sp32)) :=
  propLogic1 _ _ fact2909 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2911 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic12 _ _ _ fact2908 fact2910 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (sp32)))

private theorem fact2912 : WeaklyLocallyCompactSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2913 : ¬(LocallyCompactSpace (sp32)) :=
  propLogic13 _ _ fact1272 («conditional_rule.open-extension-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2914 : ¬(RegularSpace (sp32)) :=
  propLogic39 _ _ _ fact2912 fact2913 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-locally-compact» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2915 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic0 _ _ fact2914 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2916 : CompletelyNormalSpace (sp32) :=
  propLogic14 _ _ fact1278 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2917 : PreconnectedSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2918 : TopologyByExample.PathPreconnectedSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2919 : TopologyByExample.ScatteredSpace (sp32) :=
  propLogic14 _ _ fact1285 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2920 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic8 _ _ _ fact2919 fact2910 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2921 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic13 _ _ fact1288 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2922 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic13 _ _ fact1290 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2923 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic129 _ _ _ fact1292 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2924 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic62 _ _ fact1874 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2925 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic183 _ _ _ _ fact2924 fact2919 fact2921 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X := (sp32))
    (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2926 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic48 _ _ _ fact2918 fact2910 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2927 : ¬(DiscreteTopology (sp32)) :=
  propLogic0 _ _ fact2921 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2928 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic9 _ _ _ fact2917 fact2927 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2929 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic1 _ _ fact2906 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp32)))

private theorem fact2930 : ¬(SecondCountableTopology (sp32)) :=
  propLogic13 _ _ fact1878 («conditional_rule.open-extension-second-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact2931 : ¬(IndiscreteTopology (sp32)) :=
  propLogic0 _ _ fact2930 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2932 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic9 _ _ _ fact2917 fact2931 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2933 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic1 _ _ fact2900 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2934 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic0 _ _ fact2933 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp32)))

private theorem fact2935 : TopologyByExample.CountablyParacompactSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2936 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic3 _ _ fact2935 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2937 : ParacompactSpace (sp32) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))
-- 000001111000000000000000000000: sum(double-pointed-reals, balogh-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness17 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(T25Space ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space))) ∧ (CompletelyRegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space))) ∧ (NormalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.Balogh.Space))) ∧ (CompletelyNormalSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.Balogh.Space))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Balogh.Space)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6, fact7,
    fact8, fact9, fact14, fact15, fact16, fact18, fact20, fact24, fact25, fact27, fact28, fact29,
    fact30, fact31, fact32, fact33, fact34, fact36, fact38, fact39, fact43, fact45⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises17 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space))
    = (fun i ↦ (480 : Nat).testBit i.val) :=
  Core.mk_realises 480 (dec_false fact0) (dec_false fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_true fact5) (dec_true fact6) (dec_true fact7) (dec_true fact8)
    (dec_false fact9) (dec_false fact14) (dec_false fact15) (dec_false fact16) (dec_false fact18)
    (dec_false fact20) (dec_false fact24) (dec_false fact25) (dec_false fact27) (dec_false fact28)
    (dec_false fact29) (dec_false fact30) (dec_false fact31) (dec_false fact32) (dec_false fact33)
    (dec_false fact34) (dec_false fact36) (dec_false fact38) (dec_false fact39) (dec_false fact43)
    (dec_false fact45)

/-- Existence of the indicated topological profile. -/
theorem existsRow17 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (480 :
    Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Balogh.Space)), inferInstance, realises17⟩
-- 111111111000000000000000000000: sum(balogh-dowker, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness18 : (T0Space ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧ (T1Space
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧ (T2Space ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))
    ∧ (T25Space ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧
    (RegularSpace ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧ (NormalSpace ((TopologyByExample.Balogh.Space) ⊕
    (ℝ))) ∧ (CompletelyNormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℝ))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) ∧ (¬(CompactSpace ((TopologyByExample.Balogh.Space)
    ⊕ (ℝ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Balogh.Space) ⊕ (ℝ)))) := ⟨fact46, fact47,
    fact48, fact49, fact50, fact51, fact52, fact53, fact54, fact55, fact56, fact57, fact58, fact59,
    fact60, fact61, fact62, fact64, fact65, fact63, fact66, fact67, fact68, fact69, fact70, fact71,
    fact72, fact73, fact74, fact75⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises18 : Core.studyRow ((TopologyByExample.Balogh.Space) ⊕ (ℝ)) = (fun i ↦ (511 :
    Nat).testBit i.val) :=
  Core.mk_realises 511 (dec_true fact46) (dec_true fact47) (dec_true fact48) (dec_true fact49)
    (dec_true fact50) (dec_true fact51) (dec_true fact52) (dec_true fact53) (dec_true fact54)
    (dec_false fact55) (dec_false fact56) (dec_false fact57) (dec_false fact58) (dec_false fact59)
    (dec_false fact60) (dec_false fact61) (dec_false fact62) (dec_false fact64) (dec_false fact65)
    (dec_false fact63) (dec_false fact66) (dec_false fact67) (dec_false fact68) (dec_false fact69)
    (dec_false fact70) (dec_false fact71) (dec_false fact72) (dec_false fact73) (dec_false fact74)
    (dec_false fact75)

/-- Existence of the indicated topological profile. -/
theorem existsRow18 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (511 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Space) ⊕ (ℝ)), inferInstance, realises18⟩
-- 000001111010000000000000000000: wedge( balogh-arc-space, wedge( indiscrete-loop-blowup(
--   closed-long-ray), pseudo-arc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness36 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))))) := ⟨fact78,
    fact80, fact82, fact84, fact86, fact88, fact90, fact92, fact94, fact95, fact97, fact99,
    fact101, fact103, fact105, fact107, fact112, fact113, fact114, fact115, fact116, fact117,
    fact118, fact119, fact120, fact121, fact122, fact123, fact124, fact125⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises36 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))
    (TopologyByExample.PseudoArcConstruction.Space))) = (fun i ↦ (1504 : Nat).testBit i.val) :=
  Core.mk_realises 1504 (dec_false fact78) (dec_false fact80) (dec_false fact82) (dec_false fact84)
    (dec_false fact86) (dec_true fact88) (dec_true fact90) (dec_true fact92) (dec_true fact94)
    (dec_false fact95) (dec_true fact97) (dec_false fact99) (dec_false fact101) (dec_false fact103)
    (dec_false fact105) (dec_false fact107) (dec_false fact112) (dec_false fact113) (dec_false
    fact114) (dec_false fact115) (dec_false fact116) (dec_false fact117) (dec_false fact118)
    (dec_false fact119) (dec_false fact120) (dec_false fact121) (dec_false fact122) (dec_false
    fact123) (dec_false fact124) (dec_false fact125)

/-- Existence of the indicated topological profile. -/
theorem existsRow36 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1504 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) (TopologyByExample.PseudoArcConstruction.Space))), inferInstance,
    realises36⟩
-- 111111111010000000000000000000: wedge(balogh-arc-space, wedge(closed-long-ray, pseudo-arc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness37 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))))) := ⟨fact128, fact130, fact132, fact134,
    fact136, fact138, fact140, fact142, fact144, fact145, fact147, fact149, fact151, fact153,
    fact155, fact157, fact160, fact161, fact162, fact163, fact164, fact165, fact166, fact167,
    fact168, fact169, fact170, fact171, fact172, fact173⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises37 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PseudoArcConstruction.Space))) = (fun i ↦ (1535 :
    Nat).testBit i.val) :=
  Core.mk_realises 1535 (dec_true fact128) (dec_true fact130) (dec_true fact132) (dec_true fact134)
    (dec_true fact136) (dec_true fact138) (dec_true fact140) (dec_true fact142) (dec_true fact144)
    (dec_false fact145) (dec_true fact147) (dec_false fact149) (dec_false fact151) (dec_false
    fact153) (dec_false fact155) (dec_false fact157) (dec_false fact160) (dec_false fact161)
    (dec_false fact162) (dec_false fact163) (dec_false fact164) (dec_false fact165) (dec_false
    fact166) (dec_false fact167) (dec_false fact168) (dec_false fact169) (dec_false fact170)
    (dec_false fact171) (dec_false fact172) (dec_false fact173)

/-- Existence of the indicated topological profile. -/
theorem existsRow37 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1535 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PseudoArcConstruction.Space))), inferInstance, realises37⟩
-- 000001111011000000000000000000: wedge( balogh-arc-space, wedge( indiscrete-tail-blowup(
--   long-circle), indiscrete-tail-blowup( warsaw-circle)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness48 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))))) := ⟨fact174,
    fact175, fact176, fact177, fact178, fact179, fact180, fact181, fact182, fact183, fact184,
    fact185, fact186, fact187, fact188, fact189, fact193, fact194, fact195, fact196, fact197,
    fact198, fact199, fact200, fact201, fact202, fact203, fact204, fact205, fact206⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises48 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) = (fun i ↦ (3552 :
    Nat).testBit i.val) :=
  Core.mk_realises 3552 (dec_false fact174) (dec_false fact175) (dec_false fact176) (dec_false
    fact177) (dec_false fact178) (dec_true fact179) (dec_true fact180) (dec_true fact181) (dec_true
    fact182) (dec_false fact183) (dec_true fact184) (dec_true fact185) (dec_false fact186)
    (dec_false fact187) (dec_false fact188) (dec_false fact189) (dec_false fact193) (dec_false
    fact194) (dec_false fact195) (dec_false fact196) (dec_false fact197) (dec_false fact198)
    (dec_false fact199) (dec_false fact200) (dec_false fact201) (dec_false fact202) (dec_false
    fact203) (dec_false fact204) (dec_false fact205) (dec_false fact206)

/-- Existence of the indicated topological profile. -/
theorem existsRow48 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3552 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))), inferInstance, realises48⟩
-- 000001111000010000000000000000: sum(balogh-arc-space, sum(closed-long-ray, indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness85 : (¬(T0Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (¬(T1Space
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(T2Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕
    (WithTopology Bool ⊤))))) ∧ (¬(T25Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (RegularSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤)))) ∧ (CompletelyRegularSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)))) ∧ (NormalSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤)))) ∧ (CompletelyNormalSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (LocallyConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) ∧ (¬(CompactSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))))) ∧ (¬(ParacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))))) := ⟨fact208, fact210, fact212, fact214,
    fact216, fact218, fact220, fact222, fact224, fact225, fact229, fact230, fact231, fact233,
    fact235, fact237, fact238, fact239, fact240, fact241, fact242, fact243, fact244, fact245,
    fact246, fact247, fact248, fact249, fact250, fact251⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises85 : Core.studyRow ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (WithTopology Bool ⊤))) = (fun i ↦ (8672 : Nat).testBit i.val) :=
  Core.mk_realises 8672 (dec_false fact208) (dec_false fact210) (dec_false fact212) (dec_false
    fact214) (dec_false fact216) (dec_true fact218) (dec_true fact220) (dec_true fact222) (dec_true
    fact224) (dec_false fact225) (dec_false fact229) (dec_false fact230) (dec_false fact231)
    (dec_true fact233) (dec_false fact235) (dec_false fact237) (dec_false fact238) (dec_false
    fact239) (dec_false fact240) (dec_false fact241) (dec_false fact242) (dec_false fact243)
    (dec_false fact244) (dec_false fact245) (dec_false fact246) (dec_false fact247) (dec_false
    fact248) (dec_false fact249) (dec_false fact250) (dec_false fact251)

/-- Existence of the indicated topological profile. -/
theorem existsRow85 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8672 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (WithTopology Bool
    ⊤))), inferInstance, realises85⟩
-- 111111111000010000000000000000: sum( balogh-arc-space, product( closed-long-ray,
--   discrete-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness86 : (T0Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ)))) ∧ (T1Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ)))) ∧ (T2Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ)))) ∧ (T25Space ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ)))) ∧
    (RegularSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))
    ∧ (CompletelyRegularSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ)))) ∧ (NormalSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((OnePoint TopologyByExample.LongRay) × (ℕ)))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (LocallyConnectedSpace ((TopologyByExample.Balogh.Arcs)
    ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Balogh.Arcs)
    ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) ×
    (ℕ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(CompactSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((OnePoint TopologyByExample.LongRay) × (ℕ))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))))) := ⟨fact253,
    fact255, fact257, fact259, fact261, fact263, fact265, fact268, fact270, fact271, fact273,
    fact274, fact275, fact277, fact279, fact281, fact282, fact284, fact285, fact283, fact286,
    fact287, fact288, fact289, fact290, fact291, fact292, fact293, fact294, fact295⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises86 : Core.studyRow ((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint
    TopologyByExample.LongRay) × (ℕ))) = (fun i ↦ (8703 : Nat).testBit i.val) :=
  Core.mk_realises 8703 (dec_true fact253) (dec_true fact255) (dec_true fact257) (dec_true fact259)
    (dec_true fact261) (dec_true fact263) (dec_true fact265) (dec_true fact268) (dec_true fact270)
    (dec_false fact271) (dec_false fact273) (dec_false fact274) (dec_false fact275) (dec_true
    fact277) (dec_false fact279) (dec_false fact281) (dec_false fact282) (dec_false fact284)
    (dec_false fact285) (dec_false fact283) (dec_false fact286) (dec_false fact287) (dec_false
    fact288) (dec_false fact289) (dec_false fact290) (dec_false fact291) (dec_false fact292)
    (dec_false fact293) (dec_false fact294) (dec_false fact295)

/-- Existence of the indicated topological profile. -/
theorem existsRow86 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8703 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Arcs) ⊕ ((OnePoint TopologyByExample.LongRay) × (ℕ))), inferInstance,
    realises86⟩
-- 100000000010010000000000000000: wedge( bernstein-connected-set, closed-extension(
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness88 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))))) := ⟨fact298, fact301, fact303, fact305, fact307,
    fact309, fact311, fact318, fact322, fact324, fact327, fact328, fact329, fact332, fact333,
    fact334, fact336, fact337, fact335, fact339, fact340, fact341, fact342, fact343, fact344,
    fact346, fact347, fact353, fact354, fact357⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises88 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.ClosedExtension
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (9217 : Nat).testBit i.val) :=
  Core.mk_realises 9217 (dec_true fact298) (dec_false fact301) (dec_false fact303) (dec_false
    fact305) (dec_false fact307) (dec_false fact309) (dec_false fact311) (dec_false fact318)
    (dec_false fact322) (dec_false fact324) (dec_true fact327) (dec_false fact328) (dec_false
    fact329) (dec_true fact332) (dec_false fact333) (dec_false fact334) (dec_false fact336)
    (dec_false fact337) (dec_false fact335) (dec_false fact339) (dec_false fact340) (dec_false
    fact341) (dec_false fact342) (dec_false fact343) (dec_false fact344) (dec_false fact346)
    (dec_false fact347) (dec_false fact353) (dec_false fact354) (dec_false fact357)

/-- Existence of the indicated topological profile. -/
theorem existsRow88 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9217 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.ClosedExtension (TopologyByExample.BernsteinPlane.carrier))), inferInstance,
    realises88⟩
-- 000001111010010000000000000000: indiscrete-tail-blowup(wedge(balogh-arc-space, closed-long-ray))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness104 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))))) := ⟨fact359, fact360,
    fact361, fact362, fact363, fact365, fact367, fact369, fact371, fact373, fact375, fact377,
    fact378, fact380, fact382, fact383, fact384, fact385, fact386, fact387, fact388, fact389,
    fact390, fact391, fact392, fact393, fact394, fact396, fact398, fact400⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises104 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))) = (fun i ↦ (9696 : Nat).testBit i.val) :=
  Core.mk_realises 9696 (dec_false fact359) (dec_false fact360) (dec_false fact361) (dec_false
    fact362) (dec_false fact363) (dec_true fact365) (dec_true fact367) (dec_true fact369) (dec_true
    fact371) (dec_false fact373) (dec_true fact375) (dec_false fact377) (dec_false fact378)
    (dec_true fact380) (dec_false fact382) (dec_false fact383) (dec_false fact384) (dec_false
    fact385) (dec_false fact386) (dec_false fact387) (dec_false fact388) (dec_false fact389)
    (dec_false fact390) (dec_false fact391) (dec_false fact392) (dec_false fact393) (dec_false
    fact394) (dec_false fact396) (dec_false fact398) (dec_false fact400)

/-- Existence of the indicated topological profile. -/
theorem existsRow104 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9696 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))), inferInstance,
    realises104⟩
-- 111111111010010000000000000000: wedge(balogh-arc-space, closed-long-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness105 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.LongRay))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))) ∧ (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.LongRay)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)))) := ⟨fact401, fact402, fact403, fact404, fact405, fact364,
    fact366, fact368, fact370, fact372, fact374, fact376, fact406, fact379, fact381, fact407,
    fact410, fact411, fact412, fact413, fact414, fact415, fact416, fact417, fact418, fact419,
    fact420, fact395, fact397, fact399⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises105 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.LongRay)) = (fun i ↦ (9727 :
    Nat).testBit i.val) :=
  Core.mk_realises 9727 (dec_true fact401) (dec_true fact402) (dec_true fact403) (dec_true fact404)
    (dec_true fact405) (dec_true fact364) (dec_true fact366) (dec_true fact368) (dec_true fact370)
    (dec_false fact372) (dec_true fact374) (dec_false fact376) (dec_false fact406) (dec_true
    fact379) (dec_false fact381) (dec_false fact407) (dec_false fact410) (dec_false fact411)
    (dec_false fact412) (dec_false fact413) (dec_false fact414) (dec_false fact415) (dec_false
    fact416) (dec_false fact417) (dec_false fact418) (dec_false fact419) (dec_false fact420)
    (dec_false fact395) (dec_false fact397) (dec_false fact399)

/-- Existence of the indicated topological profile. -/
theorem existsRow105 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9727 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.LongRay)), inferInstance, realises105⟩
-- 000001111011010000000000000000: wedge(balogh-arc-space, indiscrete-tail-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness116 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) :=
    ⟨fact421, fact422, fact423, fact424, fact425, fact426, fact427, fact428, fact429, fact430,
    fact431, fact432, fact433, fact434, fact435, fact436, fact437, fact438, fact439, fact440,
    fact441, fact442, fact443, fact444, fact445, fact446, fact447, fact448, fact449, fact450⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises116 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (11744 : Nat).testBit i.val) :=
  Core.mk_realises 11744 (dec_false fact421) (dec_false fact422) (dec_false fact423) (dec_false
    fact424) (dec_false fact425) (dec_true fact426) (dec_true fact427) (dec_true fact428) (dec_true
    fact429) (dec_false fact430) (dec_true fact431) (dec_true fact432) (dec_false fact433)
    (dec_true fact434) (dec_false fact435) (dec_false fact436) (dec_false fact437) (dec_false
    fact438) (dec_false fact439) (dec_false fact440) (dec_false fact441) (dec_false fact442)
    (dec_false fact443) (dec_false fact444) (dec_false fact445) (dec_false fact446) (dec_false
    fact447) (dec_false fact448) (dec_false fact449) (dec_false fact450)

/-- Existence of the indicated topological profile. -/
theorem existsRow116 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11744
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))),
    inferInstance, realises116⟩
-- 000001111011110000000000000000: wedge( balogh-arc-space, uniform-cone( product(
--   bernstein-connected-set, indiscrete-pair)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness134 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤))))) ∧ (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤))))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))))) := ⟨fact454, fact457,
    fact460, fact463, fact466, fact469, fact472, fact476, fact480, fact481, fact484, fact485,
    fact487, fact490, fact493, fact495, fact499, fact500, fact501, fact502, fact503, fact504,
    fact505, fact506, fact507, fact508, fact509, fact510, fact511, fact512⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises134 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool ⊤)))) = (fun i ↦ (15840 :
    Nat).testBit i.val) :=
  Core.mk_realises 15840 (dec_false fact454) (dec_false fact457) (dec_false fact460) (dec_false
    fact463) (dec_false fact466) (dec_true fact469) (dec_true fact472) (dec_true fact476) (dec_true
    fact480) (dec_false fact481) (dec_true fact484) (dec_true fact485) (dec_true fact487) (dec_true
    fact490) (dec_false fact493) (dec_false fact495) (dec_false fact499) (dec_false fact500)
    (dec_false fact501) (dec_false fact502) (dec_false fact503) (dec_false fact504) (dec_false
    fact505) (dec_false fact506) (dec_false fact507) (dec_false fact508) (dec_false fact509)
    (dec_false fact510) (dec_false fact511) (dec_false fact512)

/-- Existence of the indicated topological profile. -/
theorem existsRow134 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15840
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) × (WithTopology Bool
    ⊤)))), inferInstance, realises134⟩
-- 111111111011110000000000000000: wedge(balogh-arc-space, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness135 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs)
    (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact513, fact514, fact515, fact516, fact517,
    fact518, fact519, fact520, fact521, fact522, fact523, fact524, fact525, fact526, fact527,
    fact528, fact530, fact531, fact532, fact533, fact534, fact535, fact536, fact537, fact538,
    fact539, fact540, fact541, fact542, fact543⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises135 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Arcs) (OnePoint TopologyByExample.OpenLongRay)) = (fun i ↦ (15871 :
    Nat).testBit i.val) :=
  Core.mk_realises 15871 (dec_true fact513) (dec_true fact514) (dec_true fact515) (dec_true
    fact516) (dec_true fact517) (dec_true fact518) (dec_true fact519) (dec_true fact520) (dec_true
    fact521) (dec_false fact522) (dec_true fact523) (dec_true fact524) (dec_true fact525) (dec_true
    fact526) (dec_false fact527) (dec_false fact528) (dec_false fact530) (dec_false fact531)
    (dec_false fact532) (dec_false fact533) (dec_false fact534) (dec_false fact535) (dec_false
    fact536) (dec_false fact537) (dec_false fact538) (dec_false fact539) (dec_false fact540)
    (dec_false fact541) (dec_false fact542) (dec_false fact543)

/-- Existence of the indicated topological profile. -/
theorem existsRow135 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15871
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Arcs) (OnePoint
    TopologyByExample.OpenLongRay)), inferInstance, realises135⟩
-- 000001111000011000000000000000: sum(balogh-arc-space, sum(indiscrete-pair, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness146 : (¬(T0Space ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T2Space ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (RegularSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (NormalSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(CompactSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) := ⟨fact544, fact546, fact548, fact550, fact552, fact554,
    fact556, fact558, fact560, fact561, fact563, fact564, fact565, fact567, fact569, fact571,
    fact572, fact573, fact574, fact575, fact576, fact577, fact578, fact579, fact580, fact581,
    fact582, fact583, fact584, fact585⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises146 : Core.studyRow ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) = (fun i ↦ (25056 : Nat).testBit i.val) :=
  Core.mk_realises 25056 (dec_false fact544) (dec_false fact546) (dec_false fact548) (dec_false
    fact550) (dec_false fact552) (dec_true fact554) (dec_true fact556) (dec_true fact558) (dec_true
    fact560) (dec_false fact561) (dec_false fact563) (dec_false fact564) (dec_false fact565)
    (dec_true fact567) (dec_true fact569) (dec_false fact571) (dec_false fact572) (dec_false
    fact573) (dec_false fact574) (dec_false fact575) (dec_false fact576) (dec_false fact577)
    (dec_false fact578) (dec_false fact579) (dec_false fact580) (dec_false fact581) (dec_false
    fact582) (dec_false fact583) (dec_false fact584) (dec_false fact585)

/-- Existence of the indicated topological profile. -/
theorem existsRow146 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (25056
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))),
    inferInstance, realises146⟩
-- 000001111011011000000000000000: indiscrete-tail-blowup(balogh-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness157 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)))) := ⟨fact586,
    fact587, fact590, fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact598,
    fact588, fact589, fact599, fact600, fact601, fact602, fact603, fact604, fact605, fact606,
    fact607, fact608, fact609, fact610, fact611, fact612, fact613, fact614, fact615⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises157 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Balogh.Arcs)) = (fun i ↦ (28128 : Nat).testBit i.val) :=
  Core.mk_realises 28128 (dec_false fact586) (dec_false fact587) (dec_false fact590) (dec_false
    fact591) (dec_false fact592) (dec_true fact593) (dec_true fact594) (dec_true fact595) (dec_true
    fact596) (dec_false fact597) (dec_true fact598) (dec_true fact588) (dec_false fact589)
    (dec_true fact599) (dec_true fact600) (dec_false fact601) (dec_false fact602) (dec_false
    fact603) (dec_false fact604) (dec_false fact605) (dec_false fact606) (dec_false fact607)
    (dec_false fact608) (dec_false fact609) (dec_false fact610) (dec_false fact611) (dec_false
    fact612) (dec_false fact613) (dec_false fact614) (dec_false fact615)

/-- Existence of the indicated topological profile. -/
theorem existsRow157 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (28128
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Balogh.Arcs)), inferInstance,
    realises157⟩
-- 000001111011111000000000000000: indiscrete-loop-blowup(balogh-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness168 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)))) := ⟨fact616,
    fact617, fact620, fact621, fact622, fact623, fact624, fact625, fact626, fact627, fact628,
    fact629, fact630, fact631, fact618, fact619, fact632, fact633, fact634, fact635, fact636,
    fact637, fact638, fact639, fact640, fact641, fact642, fact643, fact644, fact645⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises168 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Balogh.Arcs)) = (fun i ↦ (32224 : Nat).testBit i.val) :=
  Core.mk_realises 32224 (dec_false fact616) (dec_false fact617) (dec_false fact620) (dec_false
    fact621) (dec_false fact622) (dec_true fact623) (dec_true fact624) (dec_true fact625) (dec_true
    fact626) (dec_false fact627) (dec_true fact628) (dec_true fact629) (dec_true fact630) (dec_true
    fact631) (dec_true fact618) (dec_false fact619) (dec_false fact632) (dec_false fact633)
    (dec_false fact634) (dec_false fact635) (dec_false fact636) (dec_false fact637) (dec_false
    fact638) (dec_false fact639) (dec_false fact640) (dec_false fact641) (dec_false fact642)
    (dec_false fact643) (dec_false fact644) (dec_false fact645)

/-- Existence of the indicated topological profile. -/
theorem existsRow168 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (32224
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Balogh.Arcs)), inferInstance,
    realises168⟩
-- 000001111000011100000000000000: sum(balogh-arc-space, sum(indiscrete-reals, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness186 : (¬(T0Space ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology
    (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T2Space ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (RegularSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (NormalSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology
    (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology
    (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ)
    ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕
    ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(CompactSpace
    ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))))) := ⟨fact646, fact647, fact648, fact649, fact650, fact651,
    fact652, fact653, fact654, fact655, fact658, fact659, fact660, fact661, fact662, fact663,
    fact664, fact665, fact666, fact667, fact668, fact669, fact670, fact671, fact672, fact673,
    fact674, fact675, fact676, fact677⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises186 : Core.studyRow ((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕
    (TopologyByExample.LongLine))) = (fun i ↦ (57824 : Nat).testBit i.val) :=
  Core.mk_realises 57824 (dec_false fact646) (dec_false fact647) (dec_false fact648) (dec_false
    fact649) (dec_false fact650) (dec_true fact651) (dec_true fact652) (dec_true fact653) (dec_true
    fact654) (dec_false fact655) (dec_false fact658) (dec_false fact659) (dec_false fact660)
    (dec_true fact661) (dec_true fact662) (dec_true fact663) (dec_false fact664) (dec_false
    fact665) (dec_false fact666) (dec_false fact667) (dec_false fact668) (dec_false fact669)
    (dec_false fact670) (dec_false fact671) (dec_false fact672) (dec_false fact673) (dec_false
    fact674) (dec_false fact675) (dec_false fact676) (dec_false fact677)

/-- Existence of the indicated topological profile. -/
theorem existsRow186 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57824
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Arcs) ⊕ ((WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine))),
    inferInstance, realises186⟩
-- 111111111000011100000000000000: product(balogh-arc-space, discrete-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness187 : (T0Space ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (T1Space
    ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (T2Space ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧
    (T25Space ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧
    (RegularSpace ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (NormalSpace ((TopologyByExample.Balogh.Arcs) ×
    (ℕ))) ∧ (CompletelyNormalSpace ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Balogh.Arcs) × (ℕ)))) ∧ (¬(CompactSpace ((TopologyByExample.Balogh.Arcs) ×
    (ℕ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Balogh.Arcs) × (ℕ)))) := ⟨fact678, fact679,
    fact680, fact681, fact682, fact683, fact684, fact685, fact686, fact687, fact688, fact689,
    fact690, fact691, fact692, fact693, fact695, fact696, fact697, fact698, fact699, fact700,
    fact701, fact702, fact703, fact704, fact705, fact706, fact707, fact708⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises187 : Core.studyRow ((TopologyByExample.Balogh.Arcs) × (ℕ)) = (fun i ↦ (57855 :
    Nat).testBit i.val) :=
  Core.mk_realises 57855 (dec_true fact678) (dec_true fact679) (dec_true fact680) (dec_true
    fact681) (dec_true fact682) (dec_true fact683) (dec_true fact684) (dec_true fact685) (dec_true
    fact686) (dec_false fact687) (dec_false fact688) (dec_false fact689) (dec_false fact690)
    (dec_true fact691) (dec_true fact692) (dec_true fact693) (dec_false fact695) (dec_false
    fact696) (dec_false fact697) (dec_false fact698) (dec_false fact699) (dec_false fact700)
    (dec_false fact701) (dec_false fact702) (dec_false fact703) (dec_false fact704) (dec_false
    fact705) (dec_false fact706) (dec_false fact707) (dec_false fact708)

/-- Existence of the indicated topological profile. -/
theorem existsRow187 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57855
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Arcs) × (ℕ)), inferInstance, realises187⟩
-- 000001111011111100000000000000: product(balogh-arc-space, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness208 : (¬(T0Space ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Arcs) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool
    ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤))) ∧
    (NormalSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤))) ∧
    (CompletelyNormalSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool
    ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology
    Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology
    Bool ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Balogh.Arcs) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Arcs)
    × (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.Balogh.Arcs) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Arcs) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Balogh.Arcs) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Balogh.Arcs)
    × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Balogh.Arcs) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Balogh.Arcs)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology
    Bool ⊤)))) ∧ (¬(CompactSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)))) := ⟨fact709,
    fact710, fact711, fact712, fact713, fact714, fact715, fact716, fact717, fact718, fact719,
    fact720, fact721, fact722, fact723, fact724, fact725, fact726, fact727, fact728, fact729,
    fact730, fact731, fact732, fact733, fact734, fact735, fact736, fact737, fact738⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises208 : Core.studyRow ((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)) =
    (fun i ↦ (64992 : Nat).testBit i.val) :=
  Core.mk_realises 64992 (dec_false fact709) (dec_false fact710) (dec_false fact711) (dec_false
    fact712) (dec_false fact713) (dec_true fact714) (dec_true fact715) (dec_true fact716) (dec_true
    fact717) (dec_false fact718) (dec_true fact719) (dec_true fact720) (dec_true fact721) (dec_true
    fact722) (dec_true fact723) (dec_true fact724) (dec_false fact725) (dec_false fact726)
    (dec_false fact727) (dec_false fact728) (dec_false fact729) (dec_false fact730) (dec_false
    fact731) (dec_false fact732) (dec_false fact733) (dec_false fact734) (dec_false fact735)
    (dec_false fact736) (dec_false fact737) (dec_false fact738)

/-- Existence of the indicated topological profile. -/
theorem existsRow208 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64992
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Arcs) × (WithTopology Bool ⊤)), inferInstance, realises208⟩
-- 111111111011111100000000000000: balogh-arc-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness209 : (T0Space TopologyByExample.Balogh.Arcs) ∧ (T1Space
    TopologyByExample.Balogh.Arcs) ∧ (T2Space TopologyByExample.Balogh.Arcs) ∧ (T25Space
    TopologyByExample.Balogh.Arcs) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Balogh.Arcs) ∧ (RegularSpace TopologyByExample.Balogh.Arcs) ∧
    (CompletelyRegularSpace TopologyByExample.Balogh.Arcs) ∧ (NormalSpace
    TopologyByExample.Balogh.Arcs) ∧ (CompletelyNormalSpace TopologyByExample.Balogh.Arcs) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.Balogh.Arcs)) ∧ (PreconnectedSpace
    TopologyByExample.Balogh.Arcs) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Balogh.Arcs) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.Balogh.Arcs) ∧ (LocallyConnectedSpace TopologyByExample.Balogh.Arcs) ∧
    (LocallyPathConnectedSpace TopologyByExample.Balogh.Arcs) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Balogh.Arcs) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Balogh.Arcs)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Balogh.Arcs)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Balogh.Arcs)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Balogh.Arcs)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.Balogh.Arcs)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Balogh.Arcs)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Balogh.Arcs)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.Balogh.Arcs)) ∧ (¬(DiscreteTopology
    TopologyByExample.Balogh.Arcs)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Balogh.Arcs)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Balogh.Arcs)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Balogh.Arcs)) ∧ (¬(CompactSpace TopologyByExample.Balogh.Arcs)) ∧
    (¬(ParacompactSpace TopologyByExample.Balogh.Arcs)) := ⟨Shared02.fact60, Shared02.fact55,
    Shared02.fact40, Shared02.fact74, Shared02.fact61, Shared02.fact68, Shared02.fact57,
    Shared02.fact54, Shared02.fact53, Shared02.fact50, Shared02.fact41, Shared02.fact43,
    Shared02.fact44, Shared02.fact66, Shared02.fact42, Shared02.fact65, fact739, fact408,
    Shared02.fact70, Shared02.fact72, Shared02.fact71, Shared02.fact73, Shared02.fact75,
    Shared02.fact69, Shared02.fact59, Shared02.fact51, Shared02.fact52, Shared02.fact45,
    Shared02.fact48, Shared02.fact67⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises209 : Core.studyRow (TopologyByExample.Balogh.Arcs) = (fun i ↦ (65023 :
    Nat).testBit i.val) :=
  Core.mk_realises 65023 (dec_true Shared02.fact60) (dec_true Shared02.fact55) (dec_true
    Shared02.fact40) (dec_true Shared02.fact74) (dec_true Shared02.fact61) (dec_true
    Shared02.fact68) (dec_true Shared02.fact57) (dec_true Shared02.fact54) (dec_true
    Shared02.fact53) (dec_false Shared02.fact50) (dec_true Shared02.fact41) (dec_true
    Shared02.fact43) (dec_true Shared02.fact44) (dec_true Shared02.fact66) (dec_true
    Shared02.fact42) (dec_true Shared02.fact65) (dec_false fact739) (dec_false fact408) (dec_false
    Shared02.fact70) (dec_false Shared02.fact72) (dec_false Shared02.fact71) (dec_false
    Shared02.fact73) (dec_false Shared02.fact75) (dec_false Shared02.fact69) (dec_false
    Shared02.fact59) (dec_false Shared02.fact51) (dec_false Shared02.fact52) (dec_false
    Shared02.fact45) (dec_false Shared02.fact48) (dec_false Shared02.fact67)

/-- Existence of the indicated topological profile. -/
theorem existsRow209 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (65023
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Balogh.Arcs), inferInstance, realises209⟩
-- 111111111000000000010000000000: sum(balogh-dowker, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness305 : (T0Space ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space ((TopologyByExample.Balogh.Space)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (T25Space ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyNormalSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) := ⟨fact740, fact741, fact742, fact743,
    fact744, fact745, fact746, fact747, fact748, fact749, fact751, fact752, fact753, fact754,
    fact755, fact756, fact757, fact759, fact760, fact761, fact762, fact763, fact764, fact765,
    fact766, fact767, fact768, fact769, fact770, fact771⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises305 : Core.studyRow ((TopologyByExample.Balogh.Space) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (524799 : Nat).testBit i.val) :=
  Core.mk_realises 524799 (dec_true fact740) (dec_true fact741) (dec_true fact742) (dec_true
    fact743) (dec_true fact744) (dec_true fact745) (dec_true fact746) (dec_true fact747) (dec_true
    fact748) (dec_false fact749) (dec_false fact751) (dec_false fact752) (dec_false fact753)
    (dec_false fact754) (dec_false fact755) (dec_false fact756) (dec_false fact757) (dec_false
    fact759) (dec_false fact760) (dec_true fact761) (dec_false fact762) (dec_false fact763)
    (dec_false fact764) (dec_false fact765) (dec_false fact766) (dec_false fact767) (dec_false
    fact768) (dec_false fact769) (dec_false fact770) (dec_false fact771)

/-- Existence of the indicated topological profile. -/
theorem existsRow305 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524799
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Space) ⊕ (TopologyByExample.PseudoArcConstruction.Space)),
    inferInstance, realises305⟩
-- 111111111010000000010000000000: wedge( balogh-bernstein-space, wedge( lexicographic-hilbert-cube,
--   pseudo-arc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness314 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))))) := ⟨fact778, fact779, fact780, fact787,
    fact788, fact790, fact791, fact792, fact793, fact797, fact799, fact805, fact807, fact808,
    fact810, fact812, fact814, fact815, fact818, fact819, fact821, fact823, fact826, fact828,
    fact829, fact831, fact833, fact834, fact838, fact840⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises314 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bernstein) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    = (fun i ↦ (525823 : Nat).testBit i.val) :=
  Core.mk_realises 525823 (dec_true fact778) (dec_true fact779) (dec_true fact780) (dec_true
    fact787) (dec_true fact788) (dec_true fact790) (dec_true fact791) (dec_true fact792) (dec_true
    fact793) (dec_false fact797) (dec_true fact799) (dec_false fact805) (dec_false fact807)
    (dec_false fact808) (dec_false fact810) (dec_false fact812) (dec_false fact814) (dec_false
    fact815) (dec_false fact818) (dec_true fact819) (dec_false fact821) (dec_false fact823)
    (dec_false fact826) (dec_false fact828) (dec_false fact829) (dec_false fact831) (dec_false
    fact833) (dec_false fact834) (dec_false fact838) (dec_false fact840)

/-- Existence of the indicated topological profile. -/
theorem existsRow314 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525823
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bernstein)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))), inferInstance, realises314⟩
-- 111111111000010000010000000000: product(balogh-bernstein-space, discrete-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness323 : (T0Space ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (T1Space
    ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (T2Space ((TopologyByExample.Balogh.Bernstein)
    × (ℕ))) ∧ (T25Space ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧
    (RegularSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (NormalSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ))))
    ∧ (¬(CompactSpace ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Balogh.Bernstein) × (ℕ)))) := ⟨fact841, fact842, fact843, fact844, fact845,
    fact846, fact847, fact848, fact849, fact850, fact851, fact852, fact853, fact854, fact855,
    fact856, fact857, fact858, fact859, fact860, fact861, fact862, fact863, fact864, fact865,
    fact866, fact867, fact868, fact869, fact870⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises323 : Core.studyRow ((TopologyByExample.Balogh.Bernstein) × (ℕ)) = (fun i ↦
    (532991 : Nat).testBit i.val) :=
  Core.mk_realises 532991 (dec_true fact841) (dec_true fact842) (dec_true fact843) (dec_true
    fact844) (dec_true fact845) (dec_true fact846) (dec_true fact847) (dec_true fact848) (dec_true
    fact849) (dec_false fact850) (dec_false fact851) (dec_false fact852) (dec_false fact853)
    (dec_true fact854) (dec_false fact855) (dec_false fact856) (dec_false fact857) (dec_false
    fact858) (dec_false fact859) (dec_true fact860) (dec_false fact861) (dec_false fact862)
    (dec_false fact863) (dec_false fact864) (dec_false fact865) (dec_false fact866) (dec_false
    fact867) (dec_false fact868) (dec_false fact869) (dec_false fact870)

/-- Existence of the indicated topological profile. -/
theorem existsRow323 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532991
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Bernstein) × (ℕ)), inferInstance, realises323⟩
-- 111111111010010000010000000000: balogh-bernstein-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness332 : (T0Space TopologyByExample.Balogh.Bernstein) ∧ (T1Space
    TopologyByExample.Balogh.Bernstein) ∧ (T2Space TopologyByExample.Balogh.Bernstein) ∧ (T25Space
    TopologyByExample.Balogh.Bernstein) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Balogh.Bernstein) ∧ (RegularSpace TopologyByExample.Balogh.Bernstein) ∧
    (CompletelyRegularSpace TopologyByExample.Balogh.Bernstein) ∧ (NormalSpace
    TopologyByExample.Balogh.Bernstein) ∧ (CompletelyNormalSpace
    TopologyByExample.Balogh.Bernstein) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (PreconnectedSpace TopologyByExample.Balogh.Bernstein) ∧
    (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.Balogh.Bernstein)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Balogh.Bernstein)) ∧
    (LocallyConnectedSpace TopologyByExample.Balogh.Bernstein) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Balogh.Bernstein) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.Balogh.Bernstein)) ∧ (¬(DiscreteTopology TopologyByExample.Balogh.Bernstein))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.Balogh.Bernstein)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.Balogh.Bernstein)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.Balogh.Bernstein)) ∧
    (¬(CompactSpace TopologyByExample.Balogh.Bernstein)) ∧ (¬(ParacompactSpace
    TopologyByExample.Balogh.Bernstein)) := ⟨fact777, fact773, fact772, fact786, fact785, fact789,
    fact784, fact782, fact781, fact796, fact798, fact804, fact806, fact824, fact809, fact811,
    fact871, fact872, fact817, fact800, fact820, fact822, fact825, fact827, fact802, fact830,
    fact832, fact794, fact837, fact839⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises332 : Core.studyRow (TopologyByExample.Balogh.Bernstein) = (fun i ↦ (534015 :
    Nat).testBit i.val) :=
  Core.mk_realises 534015 (dec_true fact777) (dec_true fact773) (dec_true fact772) (dec_true
    fact786) (dec_true fact785) (dec_true fact789) (dec_true fact784) (dec_true fact782) (dec_true
    fact781) (dec_false fact796) (dec_true fact798) (dec_false fact804) (dec_false fact806)
    (dec_true fact824) (dec_false fact809) (dec_false fact811) (dec_false fact871) (dec_false
    fact872) (dec_false fact817) (dec_true fact800) (dec_false fact820) (dec_false fact822)
    (dec_false fact825) (dec_false fact827) (dec_false fact802) (dec_false fact830) (dec_false
    fact832) (dec_false fact794) (dec_false fact837) (dec_false fact839)

/-- Existence of the indicated topological profile. -/
theorem existsRow332 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (534015
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Balogh.Bernstein), inferInstance, realises332⟩
-- 111111111000000000011000000000: sum(erdos-norm-extension, balogh-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness376 : (T0Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T1Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T2Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T25Space ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space))) ∧ (RegularSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (NormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)))) := ⟨fact873,
    fact874, fact875, fact876, fact877, fact878, fact879, fact880, fact881, fact882, fact884,
    fact885, fact886, fact887, fact888, fact889, fact890, fact891, fact892, fact893, fact894,
    fact895, fact896, fact897, fact898, fact899, fact900, fact901, fact902, fact903⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises376 : Core.studyRow ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.Balogh.Space)) = (fun i ↦ (1573375 : Nat).testBit i.val) :=
  Core.mk_realises 1573375 (dec_true fact873) (dec_true fact874) (dec_true fact875) (dec_true
    fact876) (dec_true fact877) (dec_true fact878) (dec_true fact879) (dec_true fact880) (dec_true
    fact881) (dec_false fact882) (dec_false fact884) (dec_false fact885) (dec_false fact886)
    (dec_false fact887) (dec_false fact888) (dec_false fact889) (dec_false fact890) (dec_false
    fact891) (dec_false fact892) (dec_true fact893) (dec_true fact894) (dec_false fact895)
    (dec_false fact896) (dec_false fact897) (dec_false fact898) (dec_false fact899) (dec_false
    fact900) (dec_false fact901) (dec_false fact902) (dec_false fact903)

/-- Existence of the indicated topological profile. -/
theorem existsRow376 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1573375 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.Balogh.Space)), inferInstance,
    realises376⟩
-- 111111111000000000011100000000: sum(complete-erdos-space, balogh-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness381 : (T0Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T1Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T2Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T25Space ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space))) ∧ (RegularSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))
    ∧ (NormalSpace ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (CompletelyNormalSpace ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))
    ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TotallySeparatedSpace ((TopologyByExample.CompleteErdos)
    ⊕ (TopologyByExample.Balogh.Space))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(DiscreteTopology ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)))) := ⟨fact904, fact905,
    fact906, fact907, fact908, fact909, fact910, fact911, fact912, fact913, fact915, fact916,
    fact917, fact918, fact919, fact920, fact921, fact922, fact923, fact924, fact925, fact926,
    fact927, fact928, fact929, fact930, fact931, fact932, fact933, fact934⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises381 : Core.studyRow ((TopologyByExample.CompleteErdos) ⊕
    (TopologyByExample.Balogh.Space)) = (fun i ↦ (3670527 : Nat).testBit i.val) :=
  Core.mk_realises 3670527 (dec_true fact904) (dec_true fact905) (dec_true fact906) (dec_true
    fact907) (dec_true fact908) (dec_true fact909) (dec_true fact910) (dec_true fact911) (dec_true
    fact912) (dec_false fact913) (dec_false fact915) (dec_false fact916) (dec_false fact917)
    (dec_false fact918) (dec_false fact919) (dec_false fact920) (dec_false fact921) (dec_false
    fact922) (dec_false fact923) (dec_true fact924) (dec_true fact925) (dec_true fact926)
    (dec_false fact927) (dec_false fact928) (dec_false fact929) (dec_false fact930) (dec_false
    fact931) (dec_false fact932) (dec_false fact933) (dec_false fact934)

/-- Existence of the indicated topological profile. -/
theorem existsRow381 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (3670527 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdos) ⊕ (TopologyByExample.Balogh.Space)), inferInstance,
    realises381⟩
-- 000001111000000000000010000000: sum(balogh-dowker, odd-even)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness384 : (¬(T0Space ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology
    Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool
    ⊤))) ∧ (NormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤))) ∧
    (CompletelyNormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (ZeroDimensionalSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Balogh.Space) ⊕ (ℕ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)))) := ⟨fact935, fact936, fact937,
    fact938, fact939, fact940, fact941, fact942, fact943, fact944, fact946, fact947, fact948,
    fact949, fact950, fact951, fact952, fact953, fact954, fact955, fact956, fact957, fact958,
    fact959, fact960, fact961, fact962, fact963, fact964, fact965⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises384 : Core.studyRow ((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤))
    = (fun i ↦ (4194784 : Nat).testBit i.val) :=
  Core.mk_realises 4194784 (dec_false fact935) (dec_false fact936) (dec_false fact937) (dec_false
    fact938) (dec_false fact939) (dec_true fact940) (dec_true fact941) (dec_true fact942) (dec_true
    fact943) (dec_false fact944) (dec_false fact946) (dec_false fact947) (dec_false fact948)
    (dec_false fact949) (dec_false fact950) (dec_false fact951) (dec_false fact952) (dec_false
    fact953) (dec_false fact954) (dec_false fact955) (dec_false fact956) (dec_false fact957)
    (dec_true fact958) (dec_false fact959) (dec_false fact960) (dec_false fact961) (dec_false
    fact962) (dec_false fact963) (dec_false fact964) (dec_false fact965)

/-- Existence of the indicated topological profile. -/
theorem existsRow384 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (4194784 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Space) ⊕ (ℕ × WithTopology Bool ⊤)), inferInstance, realises384⟩
-- 111111111000000000011110000000: sum(balogh-dowker, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness387 : (T0Space ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))
    ∧ (T25Space ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧
    (RegularSpace ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (NormalSpace ((TopologyByExample.Balogh.Space) ⊕
    (ℚ))) ∧ (CompletelyNormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (ZeroDimensionalSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) ∧ (¬(CompactSpace ((TopologyByExample.Balogh.Space)
    ⊕ (ℚ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Balogh.Space) ⊕ (ℚ)))) := ⟨fact966, fact967,
    fact968, fact969, fact970, fact971, fact972, fact973, fact974, fact975, fact977, fact978,
    fact979, fact980, fact981, fact982, fact983, fact984, fact985, fact986, fact987, fact988,
    fact989, fact990, fact991, fact992, fact993, fact994, fact995, fact996⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises387 : Core.studyRow ((TopologyByExample.Balogh.Space) ⊕ (ℚ)) = (fun i ↦ (7864831 :
    Nat).testBit i.val) :=
  Core.mk_realises 7864831 (dec_true fact966) (dec_true fact967) (dec_true fact968) (dec_true
    fact969) (dec_true fact970) (dec_true fact971) (dec_true fact972) (dec_true fact973) (dec_true
    fact974) (dec_false fact975) (dec_false fact977) (dec_false fact978) (dec_false fact979)
    (dec_false fact980) (dec_false fact981) (dec_false fact982) (dec_false fact983) (dec_false
    fact984) (dec_false fact985) (dec_true fact986) (dec_true fact987) (dec_true fact988) (dec_true
    fact989) (dec_false fact990) (dec_false fact991) (dec_false fact992) (dec_false fact993)
    (dec_false fact994) (dec_false fact995) (dec_false fact996)

/-- Existence of the indicated topological profile. -/
theorem existsRow387 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (7864831 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Balogh.Space) ⊕ (ℚ)), inferInstance, realises387⟩
-- 100000000000000000000001000000: sum(appert-space, closed-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness388 : (T0Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(T1Space ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧ (¬(T2Space
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(T25Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(RegularSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧ (¬(NormalSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))))) ∧ (¬(CompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))))) := ⟨fact998, fact1005, fact1008, fact1010, fact1013, fact1020,
    fact1025, fact1030, fact1035, fact1037, fact1041, fact1043, fact1044, fact1045, fact1046,
    fact1047, fact1048, fact1049, fact1040, fact1054, fact1056, fact1058, fact1061, fact1042,
    fact1062, fact1063, fact1064, fact1069, fact1070, fact1071⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises388 : Core.studyRow ((TopologyByExample.Appert) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))) = (fun i ↦ (8388609 :
    Nat).testBit i.val) :=
  Core.mk_realises 8388609 (dec_true fact998) (dec_false fact1005) (dec_false fact1008) (dec_false
    fact1010) (dec_false fact1013) (dec_false fact1020) (dec_false fact1025) (dec_false fact1030)
    (dec_false fact1035) (dec_false fact1037) (dec_false fact1041) (dec_false fact1043) (dec_false
    fact1044) (dec_false fact1045) (dec_false fact1046) (dec_false fact1047) (dec_false fact1048)
    (dec_false fact1049) (dec_false fact1040) (dec_false fact1054) (dec_false fact1056) (dec_false
    fact1058) (dec_false fact1061) (dec_true fact1042) (dec_false fact1062) (dec_false fact1063)
    (dec_false fact1064) (dec_false fact1069) (dec_false fact1070) (dec_false fact1071)

/-- Existence of the indicated topological profile. -/
theorem existsRow388 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8388609 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (TopologyByExample.ClosedExtension (TopologyByExample.Appert))),
    inferInstance, realises388⟩
-- 100000000011011011100001000000: closed-extension(appert-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness409 : (T0Space (TopologyByExample.ClosedExtension (TopologyByExample.Appert))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.Appert)))) := ⟨fact997, fact1004,
    fact1007, fact1009, fact1012, fact1019, fact1024, fact1029, fact1034, fact1036, fact1000,
    fact999, fact1072, fact1059, fact1050, fact1073, fact1074, fact1016, fact1011, fact1053,
    fact1055, fact1057, fact1060, fact1015, fact1052, fact1076, fact1077, fact1068, fact1017,
    fact1018⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises409 : Core.studyRow (TopologyByExample.ClosedExtension (TopologyByExample.Appert))
    = (fun i ↦ (8875009 : Nat).testBit i.val) :=
  Core.mk_realises 8875009 (dec_true fact997) (dec_false fact1004) (dec_false fact1007) (dec_false
    fact1009) (dec_false fact1012) (dec_false fact1019) (dec_false fact1024) (dec_false fact1029)
    (dec_false fact1034) (dec_false fact1036) (dec_true fact1000) (dec_true fact999) (dec_false
    fact1072) (dec_true fact1059) (dec_true fact1050) (dec_false fact1073) (dec_true fact1074)
    (dec_true fact1016) (dec_true fact1011) (dec_false fact1053) (dec_false fact1055) (dec_false
    fact1057) (dec_false fact1060) (dec_true fact1015) (dec_false fact1052) (dec_false fact1076)
    (dec_false fact1077) (dec_false fact1068) (dec_false fact1017) (dec_false fact1018)

/-- Existence of the indicated topological profile. -/
theorem existsRow409 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8875009 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.Appert)), inferInstance, realises409⟩
-- 111111100000000000011111000000: sum(mad-psi-space, balogh-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness422 : (T0Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T1Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T2Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T25Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space))) ∧ (RegularSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space))) ∧ (¬(NormalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space))))
    ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.MADPsiSpace)
    ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.MADPsiSpace)
    ⊕ (TopologyByExample.Balogh.Space))) ∧ (TotallySeparatedSpace ((TopologyByExample.MADPsiSpace)
    ⊕ (TopologyByExample.Balogh.Space))) ∧ (ZeroDimensionalSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(ParacompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)))) := ⟨fact1078, fact1079, fact1080, fact1081, fact1082,
    fact1083, fact1084, fact1085, fact1086, fact1087, fact1089, fact1090, fact1091, fact1092,
    fact1093, fact1094, fact1095, fact1096, fact1097, fact1098, fact1099, fact1100, fact1101,
    fact1102, fact1103, fact1104, fact1105, fact1106, fact1107, fact1108⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises422 : Core.studyRow ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.Balogh.Space)) = (fun i ↦ (16253055 : Nat).testBit i.val) :=
  Core.mk_realises 16253055 (dec_true fact1078) (dec_true fact1079) (dec_true fact1080) (dec_true
    fact1081) (dec_true fact1082) (dec_true fact1083) (dec_true fact1084) (dec_false fact1085)
    (dec_false fact1086) (dec_false fact1087) (dec_false fact1089) (dec_false fact1090) (dec_false
    fact1091) (dec_false fact1092) (dec_false fact1093) (dec_false fact1094) (dec_false fact1095)
    (dec_false fact1096) (dec_false fact1097) (dec_true fact1098) (dec_true fact1099) (dec_true
    fact1100) (dec_true fact1101) (dec_true fact1102) (dec_false fact1103) (dec_false fact1104)
    (dec_false fact1105) (dec_false fact1106) (dec_false fact1107) (dec_false fact1108)

/-- Existence of the indicated topological profile. -/
theorem existsRow422 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (16253055 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.Balogh.Space)), inferInstance, realises422⟩
-- 111111110000000000011111000000: sum(one-point-compactification(mad-psi-space), balogh-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness423 : (T0Space ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T1Space ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T2Space ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (T25Space ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) ∧ (RegularSpace
    ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (CompletelyRegularSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (NormalSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (¬(CompletelyNormalSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(PreconnectedSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(LocallyConnectedSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TotallyDisconnectedSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) ∧ (TotallySeparatedSpace
    ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) ∧
    (ZeroDimensionalSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))) ∧ (TopologyByExample.ScatteredSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) ∧ (¬(DiscreteTopology
    ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(CompactSpace ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (¬(ParacompactSpace
    ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) :=
    ⟨Shared02.fact1167, Shared02.fact1168, Shared02.fact1169, Shared02.fact1173, Shared02.fact1162,
    Shared02.fact1165, Shared02.fact1160, Shared02.fact1163, Shared02.fact1159, Shared02.fact1164,
    fact1110, fact1114, fact1115, fact1116, fact1117, fact1118, fact1119, fact1120, fact1113,
    Shared02.fact1171, Shared02.fact1170, Shared02.fact1172, fact1121, Shared02.fact1166, fact1109,
    fact1122, fact1123, Shared02.fact1161, fact1124, fact1125⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises423 : Core.studyRow ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) = (fun i ↦ (16253183 : Nat).testBit i.val) :=
  Core.mk_realises 16253183 (dec_true Shared02.fact1167) (dec_true Shared02.fact1168) (dec_true
    Shared02.fact1169) (dec_true Shared02.fact1173) (dec_true Shared02.fact1162) (dec_true
    Shared02.fact1165) (dec_true Shared02.fact1160) (dec_true Shared02.fact1163) (dec_false
    Shared02.fact1159) (dec_false Shared02.fact1164) (dec_false fact1110) (dec_false fact1114)
    (dec_false fact1115) (dec_false fact1116) (dec_false fact1117) (dec_false fact1118) (dec_false
    fact1119) (dec_false fact1120) (dec_false fact1113) (dec_true Shared02.fact1171) (dec_true
    Shared02.fact1170) (dec_true Shared02.fact1172) (dec_true fact1121) (dec_true
    Shared02.fact1166) (dec_false fact1109) (dec_false fact1122) (dec_false fact1123) (dec_false
    Shared02.fact1161) (dec_false fact1124) (dec_false fact1125)

/-- Existence of the indicated topological profile. -/
theorem existsRow423 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (16253183 : Nat).testBit i.val) :=
  ⟨((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)), inferInstance,
    realises423⟩
-- 111111111000000000011111000000: balogh-dowker

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness424 : (T0Space TopologyByExample.Balogh.Space) ∧ (T1Space
    TopologyByExample.Balogh.Space) ∧ (T2Space TopologyByExample.Balogh.Space) ∧ (T25Space
    TopologyByExample.Balogh.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Balogh.Space) ∧ (RegularSpace TopologyByExample.Balogh.Space) ∧
    (CompletelyRegularSpace TopologyByExample.Balogh.Space) ∧ (NormalSpace
    TopologyByExample.Balogh.Space) ∧ (CompletelyNormalSpace TopologyByExample.Balogh.Space) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.Balogh.Space)) ∧ (¬(PreconnectedSpace
    TopologyByExample.Balogh.Space)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Balogh.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.Balogh.Space)) ∧ (¬(LocallyConnectedSpace TopologyByExample.Balogh.Space)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.Balogh.Space)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Balogh.Space)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Balogh.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Balogh.Space)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Balogh.Space)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Balogh.Space) ∧
    (TotallyDisconnectedSpace TopologyByExample.Balogh.Space) ∧ (TotallySeparatedSpace
    TopologyByExample.Balogh.Space) ∧ (ZeroDimensionalSpace TopologyByExample.Balogh.Space) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.Balogh.Space) ∧ (¬(DiscreteTopology
    TopologyByExample.Balogh.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Balogh.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Balogh.Space)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Balogh.Space)) ∧ (¬(CompactSpace TopologyByExample.Balogh.Space)) ∧
    (¬(ParacompactSpace TopologyByExample.Balogh.Space)) := ⟨Shared02.fact82, Shared02.fact88,
    Shared02.fact87, Shared02.fact92, Shared02.fact83, Shared02.fact86, Shared02.fact78,
    Shared02.fact84, Shared02.fact76, Shared02.fact85, fact1126, fact1127, fact1129, fact17,
    fact19, fact23, fact1130, fact1131, fact1112, Shared02.fact90, Shared02.fact89,
    Shared02.fact91, Shared02.fact77, Shared02.fact81, fact22, fact35, fact37, Shared02.fact79,
    fact42, fact44⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises424 : Core.studyRow (TopologyByExample.Balogh.Space) = (fun i ↦ (16253439 :
    Nat).testBit i.val) :=
  Core.mk_realises 16253439 (dec_true Shared02.fact82) (dec_true Shared02.fact88) (dec_true
    Shared02.fact87) (dec_true Shared02.fact92) (dec_true Shared02.fact83) (dec_true
    Shared02.fact86) (dec_true Shared02.fact78) (dec_true Shared02.fact84) (dec_true
    Shared02.fact76) (dec_false Shared02.fact85) (dec_false fact1126) (dec_false fact1127)
    (dec_false fact1129) (dec_false fact17) (dec_false fact19) (dec_false fact23) (dec_false
    fact1130) (dec_false fact1131) (dec_false fact1112) (dec_true Shared02.fact90) (dec_true
    Shared02.fact89) (dec_true Shared02.fact91) (dec_true Shared02.fact77) (dec_true
    Shared02.fact81) (dec_false fact22) (dec_false fact35) (dec_false fact37) (dec_false
    Shared02.fact79) (dec_false fact42) (dec_false fact44)

/-- Existence of the indicated topological profile. -/
theorem existsRow424 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (16253439 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Balogh.Space), inferInstance, realises424⟩
-- 111111111000000000000000000100: sum(long-line, baire-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness443 : (T0Space ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧ (T1Space
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧ (T2Space ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))
    ∧ (T25Space ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧
    (RegularSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧ (NormalSpace ((TopologyByExample.LongLine) ⊕ (ℕ →
    ℕ))) ∧ (CompletelyNormalSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.LongLine)
    ⊕ (ℕ → ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ))) ∧
    (¬(CompactSpace ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)))) := ⟨fact1133, fact1135, fact1137, fact1139,
    fact1141, fact1143, fact1145, fact1149, fact1152, fact1153, fact1156, fact1157, fact1158,
    fact1160, fact1162, fact1164, fact1165, fact1167, fact1168, fact1166, fact1169, fact1170,
    fact1171, fact1173, fact1175, fact1176, fact1177, fact1180, fact1182, fact1183⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises443 : Core.studyRow ((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)) = (fun i ↦ (134218239
    : Nat).testBit i.val) :=
  Core.mk_realises 134218239 (dec_true fact1133) (dec_true fact1135) (dec_true fact1137) (dec_true
    fact1139) (dec_true fact1141) (dec_true fact1143) (dec_true fact1145) (dec_true fact1149)
    (dec_true fact1152) (dec_false fact1153) (dec_false fact1156) (dec_false fact1157) (dec_false
    fact1158) (dec_false fact1160) (dec_false fact1162) (dec_false fact1164) (dec_false fact1165)
    (dec_false fact1167) (dec_false fact1168) (dec_false fact1166) (dec_false fact1169) (dec_false
    fact1170) (dec_false fact1171) (dec_false fact1173) (dec_false fact1175) (dec_false fact1176)
    (dec_false fact1177) (dec_true fact1180) (dec_false fact1182) (dec_false fact1183)

/-- Existence of the indicated topological profile. -/
theorem existsRow443 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218239 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLine) ⊕ (ℕ → ℕ)), inferInstance, realises443⟩
-- 000001111100000000000000000100: indiscrete-loop-blowup(bing-example-h)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness444 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))
    ∧ (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) := ⟨fact1191, fact1192, fact1193, fact1194, fact1195,
    fact1199, fact1200, fact1203, fact1204, fact1205, fact1210, fact1212, fact1217, fact1221,
    fact1223, fact1224, fact1225, fact1226, fact1227, fact1228, fact1229, fact1230, fact1231,
    fact1232, fact1235, fact1237, fact1238, fact1241, fact1244, fact1245⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises444 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)) = (fun i ↦ (134218720 : Nat).testBit i.val) :=
  Core.mk_realises 134218720 (dec_false fact1191) (dec_false fact1192) (dec_false fact1193)
    (dec_false fact1194) (dec_false fact1195) (dec_true fact1199) (dec_true fact1200) (dec_true
    fact1203) (dec_true fact1204) (dec_true fact1205) (dec_false fact1210) (dec_false fact1212)
    (dec_false fact1217) (dec_false fact1221) (dec_false fact1223) (dec_false fact1224) (dec_false
    fact1225) (dec_false fact1226) (dec_false fact1227) (dec_false fact1228) (dec_false fact1229)
    (dec_false fact1230) (dec_false fact1231) (dec_false fact1232) (dec_false fact1235) (dec_false
    fact1237) (dec_false fact1238) (dec_true fact1241) (dec_false fact1244) (dec_false fact1245)

/-- Existence of the indicated topological profile. -/
theorem existsRow444 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218720 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)), inferInstance,
    realises444⟩
-- 100000011011000000000000000100: wedge(long-line, open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness476 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) := ⟨fact1248, fact1255,
    fact1262, fact1264, fact1269, fact1274, fact1276, fact1277, fact1279, fact1280, fact1282,
    fact1284, fact1287, fact1289, fact1291, fact1293, fact1295, fact1297, fact1294, fact1298,
    fact1299, fact1300, fact1301, fact1302, fact1303, fact1304, fact1305, fact1308, fact1309,
    fact1310⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises476 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert))) =
    (fun i ↦ (134221185 : Nat).testBit i.val) :=
  Core.mk_realises 134221185 (dec_true fact1248) (dec_false fact1255) (dec_false fact1262)
    (dec_false fact1264) (dec_false fact1269) (dec_false fact1274) (dec_false fact1276) (dec_true
    fact1277) (dec_true fact1279) (dec_false fact1280) (dec_true fact1282) (dec_true fact1284)
    (dec_false fact1287) (dec_false fact1289) (dec_false fact1291) (dec_false fact1293) (dec_false
    fact1295) (dec_false fact1297) (dec_false fact1294) (dec_false fact1298) (dec_false fact1299)
    (dec_false fact1300) (dec_false fact1301) (dec_false fact1302) (dec_false fact1303) (dec_false
    fact1304) (dec_false fact1305) (dec_true fact1308) (dec_false fact1309) (dec_false fact1310)

/-- Existence of the indicated topological profile. -/
theorem existsRow476 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134221185 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))), inferInstance, realises476⟩
-- 000001111111000000000000000100: indiscrete-tail-blowup(uniform-cone(bing-example-h))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness478 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))))) := ⟨fact1312, fact1313, fact1317, fact1318,
    fact1319, fact1321, fact1323, fact1325, fact1328, fact1329, fact1331, fact1315, fact1316,
    fact1333, fact1335, fact1336, fact1337, fact1338, fact1339, fact1340, fact1341, fact1342,
    fact1343, fact1344, fact1347, fact1350, fact1351, fact1353, fact1355, fact1357⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises478 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) = (fun i ↦ (134221792 :
    Nat).testBit i.val) :=
  Core.mk_realises 134221792 (dec_false fact1312) (dec_false fact1313) (dec_false fact1317)
    (dec_false fact1318) (dec_false fact1319) (dec_true fact1321) (dec_true fact1323) (dec_true
    fact1325) (dec_true fact1328) (dec_true fact1329) (dec_true fact1331) (dec_true fact1315)
    (dec_false fact1316) (dec_false fact1333) (dec_false fact1335) (dec_false fact1336) (dec_false
    fact1337) (dec_false fact1338) (dec_false fact1339) (dec_false fact1340) (dec_false fact1341)
    (dec_false fact1342) (dec_false fact1343) (dec_false fact1344) (dec_false fact1347) (dec_false
    fact1350) (dec_false fact1351) (dec_true fact1353) (dec_false fact1355) (dec_false fact1357)

/-- Existence of the indicated topological profile. -/
theorem existsRow478 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134221792 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))), inferInstance, realises478⟩
-- 000001111111100000000000000100: uniform-cone(indiscrete-loop-blowup(bing-example-h))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00
