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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.Pseudocircle
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RationalSequence
public import LeanPool.TopologyByExample.Spaces.RationalSequenceCompactification
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RayExtensionComb
public import LeanPool.TopologyByExample.Spaces.RayExtensionRudinArc
public import LeanPool.TopologyByExample.Spaces.RealExtensions
public import LeanPool.TopologyByExample.Spaces.RealLine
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
public import LeanPool.TopologyByExample.Spaces.SuslinCantorCone
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteMetacompactExamples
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
import LeanPool.TopologyByExample.Theorems.SpecializationPairs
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard12.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : NormalSpace (sp18) :=
  propLogic45 _ _ _ fact2361 fact2328 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

private theorem fact2407 : ¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic32 _ _ Shared03.fact1012 («conditional_rule.uniform-cone-completely-normal-reflection»
    (X := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic44 _ _ _ fact2361 fact2407 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

private theorem fact2409 : ¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic13 _ _ Shared03.fact1013 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic46 _ _ _ fact2361 fact2409 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : PreconnectedSpace (sp18) :=
  propLogic43 _ _ _ fact2361 fact2373 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic45 _ _ _ fact2361 fact2372 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

private theorem fact2413 : TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic43 _ _ _ fact2361 fact2413 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : LocallyConnectedSpace (sp18) :=
  propLogic45 _ _ _ fact2361 fact2336 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : LocallyPathConnectedSpace (sp18) :=
  propLogic45 _ _ _ fact2361 fact2338
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic47 _ _ fact2361 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic24 _ _ fact2361 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact2418 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic47 _ _ fact2361 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic47 _ _ fact2361 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic0 _ _ fact2421 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic1 _ _ fact2401 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic47 _ _ fact2361 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic0 _ _ fact2395 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(DiscreteTopology (sp18)) :=
  propLogic0 _ _ fact2424 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic0 _ _ fact2400 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic0 _ _ fact2427 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic43 _ _ _ fact2361 fact2353
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : CompactSpace (sp18) :=
  propLogic43 _ _ _ fact2361 fact2355 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ParacompactSpace (sp18) :=
  propLogic45 _ _ _ fact2361 fact2357 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : T0Space (sp33) :=
  propLogic178 _ _ Shared01.fact755 Shared01.fact755 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(T1Space (sp33)) :=
  propLogic179 _ _ Shared01.fact764 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(T2Space (sp33)) :=
  propLogic179 _ _ Shared01.fact765 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(T25Space (sp33)) :=
  propLogic179 _ _ Shared01.fact769 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact754 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(RegularSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact738 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact745 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(NormalSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact761 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact744 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact763 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(PreconnectedSpace (sp33)) :=
  have _h5158 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h5159 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  have _h5162 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h5163 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact2443 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : LocallyConnectedSpace (sp33) :=
  propLogic178 _ _ Shared01.fact759 Shared01.fact759 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : LocallyPathConnectedSpace (sp33) :=
  propLogic178 _ _ Shared01.fact760 Shared01.fact760 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : TopologyByExample.LocallyArcConnectedSpace (sp33) :=
  propLogic178 _ _ Shared01.fact730 Shared01.fact730 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic0 _ _ fact2442 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic8 _ _ _ fact2445 fact2443 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  have _h5178 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  have _h5179 : Nonempty TopologyByExample.OverlappingInterval := condition1833
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact767 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact766 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact768 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact770 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact733 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(DiscreteTopology (sp33)) :=
  propLogic179 _ _ Shared01.fact734 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact739 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic179 _ _ Shared01.fact740 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic178 _ _ Shared01.fact750 Shared01.fact750 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : CompactSpace (sp33) :=
  propLogic178 _ _ Shared01.fact736 Shared01.fact736 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ParacompactSpace (sp33) :=
  propLogic178 _ _ Shared01.fact762 Shared01.fact762 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : TopologyByExample.BiconnectedSpace (sp75) :=
  propLogic3 _ _ Shared00.fact887 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : TopologyByExample.StronglyConnectedSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (ℚ)))

private theorem fact2464 : TopologyByExample.CountablyParacompactSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic3 _ _ fact2464 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : CompactSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ParacompactSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : T0Space (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact861 fact906
    («conditional_rule.wedge-t0» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : T1Space (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact829 fact911
    («conditional_rule.wedge-t1» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : T2Space (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact864 fact915
    («conditional_rule.wedge-t2» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : T25Space (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact876 fact918
    («conditional_rule.wedge-urysohn» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : TopologyByExample.FunctionallyHausdorffSpace (sp8) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact849 fact922
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : RegularSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact853 fact925
    («conditional_rule.wedge-regular» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : CompletelyRegularSpace (sp8) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact839 fact927
    («conditional_rule.wedge-completely-regular» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : NormalSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact74 fact931
    («conditional_rule.wedge-normal» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic173 _ _ _ _ _ Shared00.fact69 fact902 fact937
    («conditional_rule.wedge-completely-normal» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 fact902 fact966 («conditional_rule.wedge-perfectly-normal»
    (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(PreconnectedSpace (sp8)) :=
  propLogic111 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact49
    («conditional_rule.wedge-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(TopologyByExample.PathPreconnectedSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact39
    («conditional_rule.wedge-path-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic111 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact40
    («conditional_rule.wedge-arc-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact72
    («conditional_rule.wedge-locally-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact70
    («conditional_rule.wedge-locally-path-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact71
    («conditional_rule.wedge-locally-arc-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic0 _ _ fact2478 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact2484 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact81
    («conditional_rule.wedge-strongly-connected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : TopologyByExample.TotallyPathDisconnectedSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact871 fact945
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic9 _ _ _ fact940 fact954 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 fact902 fact2488
    («conditional_rule.wedge-totally-disconnected» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic1 _ _ fact2488 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 fact902 fact2490
    («conditional_rule.wedge-totally-separated» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic9 _ _ _ fact940 fact967 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 fact902 fact2492
    («conditional_rule.wedge-zero-dimensional» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic149 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact78
    («conditional_rule.wedge-scattered» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(DiscreteTopology (sp8)) :=
  propLogic111 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact835
    («conditional_rule.wedge-discrete» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic0 _ _ fact966 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic112 _ _ _ _ _ Shared00.fact69 fact902 fact2496 («conditional_rule.wedge-metrizable» (X
    := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic0 _ _ fact2496 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic173 _ _ _ _ _ Shared00.fact69 fact902 fact2498
    («conditional_rule.wedge-completely-metrizable» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : TopologyByExample.CountablyMetacompactSpace (sp8) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact55 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : CompactSpace (sp8) :=
  propLogic109 _ _ _ _ _ Shared00.fact69 fact902 Shared01.fact843 fact930
    («conditional_rule.wedge-compact» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ParacompactSpace (sp8) :=
  propLogic113 _ _ _ _ _ Shared00.fact69 fact902 Shared00.fact75 fact2103
    («conditional_rule.wedge-paracompact» (X := (ℕ → Bool)) (Y := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic8 _ _ _ fact911 fact2488 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(T0Space (sp51)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(T1Space (sp51)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(T2Space (sp51)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(T25Space (sp51)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : RegularSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact704 fact924 («conditional_rule.sum-regular» (X := (WithTopology
    Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : CompletelyRegularSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact681 fact920 («conditional_rule.sum-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : NormalSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact696 fact1147 («conditional_rule.sum-normal» (X := (WithTopology
    Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic93 _ _ _ fact936 («conditional_rule.sum-completely-normal» (X := (WithTopology Bool ⊤))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic93 _ _ _ fact965 («conditional_rule.sum-perfectly-normal» (X := (WithTopology Bool ⊤))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ZeroDimensionalSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact680 fact1164 («conditional_rule.sum-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

private theorem fact2515 : ¬(IndiscreteTopology (sp51)) :=
  propLogic0 _ _ fact2513 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(PreconnectedSpace (sp51)) :=
  propLogic38 _ _ _ fact2514 fact2515 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  propLogic1 _ _ fact2516 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact2517 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic93 _ _ _ fact952 («conditional_rule.sum-locally-connected» (X := (WithTopology Bool ⊤))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic93 _ _ _ fact1901 («conditional_rule.sum-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic196 _ _ _ fact2504 fact2512 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp51)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact2522 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

private theorem fact2524 : ∀ S : Set (Set TopologyByExample.RationalSequence), (∀ s ∈ S, IsOpen s
    ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  propLogic3 _ _ fact933 (fun _ ↦ «conditional_rule.separable-implies-countable-chain-condition» (X
    := (TopologyByExample.RationalSequence)))

private theorem fact2525 : ∀ S : Set (Set (sp66)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable :=
  propLogic26 _ _ fact2524 («conditional_rule.one-point-compactification-countable-chain-condition»
    (X := (TopologyByExample.RationalSequence)))

private theorem fact2526 : FirstCountableTopology TopologyByExample.RationalSequence :=
    TopologyByExample.RationalSequence.instFirstCountableTopology

private theorem fact2527 : FrechetUrysohnSpace TopologyByExample.RationalSequence :=
  propLogic4 _ _ fact2526 (fun _ ↦ «conditional_rule.first-countable-implies-frechet-urysohn» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2528 : SequentialSpace TopologyByExample.RationalSequence :=
  propLogic4 _ _ fact2527 (fun _ ↦ «conditional_rule.frechet-urysohn-implies-sequential» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2529 : ¬(TopologyByExample.FullyT4Space TopologyByExample.RationalSequence) :=
  propLogic0 _ _ fact935 (fun _ ↦ «conditional_rule.fully-t4-implies-normal» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2530 : ¬(DiscreteTopology TopologyByExample.RationalSequence) :=
  propLogic0 _ _ fact2529 (fun _ ↦ «conditional_rule.discrete-implies-fully-t4» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2531 : ¬(TopologyByExample.SequentiallyDiscreteSpace
    TopologyByExample.RationalSequence) :=
  propLogic27 _ _ _ fact2528 fact2530 (fun _ _ ↦
    «conditional_rule.sequential-sequentially-discrete-implies-discrete» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2532 : ¬(ExtremallyDisconnected TopologyByExample.RationalSequence) :=
  propLogic38 _ _ _ fact908 fact2531 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-t2-implies-sequentially-discrete» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2533 : ¬(ExtremallyDisconnected (sp66)) :=
  propLogic28 _ _ fact2532 («conditional_rule.one-point-compactification-extremally-disconnected»
    (X := (TopologyByExample.RationalSequence)))

private theorem fact2534 : ¬(TopologyByExample.FSpace (sp66)) :=
  propLogic106 _ _ _ _ fact920 fact2525 fact2533 (fun _ _ h3 ↦
    «conditional_rule.completely-regular-f-space-ccc-implies-extremally-disconnected» (X := (sp66))
    (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  propLogic1 _ _ fact2534 (fun _ ↦ «conditional_rule.strongly-connected-implies-f-space» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  propLogic254 _ _ _ fact2535 («conditional_rule.sum-strongly-connected-summands» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(DiscreteTopology (sp51)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact1180 fact986 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : CompactSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact689 fact929 («conditional_rule.sum-compact» (X := (WithTopology
    Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ParacompactSpace (sp51) :=
  propLogic137 _ _ _ Shared01.fact428 fact1916 («conditional_rule.sum-paracompact» (X :=
    (WithTopology Bool ⊤)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : T0Space (sp62) :=
  propLogic14 _ _ fact905 («conditional_rule.countable-power-t0» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : T1Space (sp62) :=
  propLogic14 _ _ fact910 («conditional_rule.countable-power-t1» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : T2Space (sp62) :=
  propLogic14 _ _ fact914 («conditional_rule.countable-power-t2» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : T25Space (sp62) :=
  propLogic14 _ _ fact917 («conditional_rule.countable-power-urysohn» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : TopologyByExample.FunctionallyHausdorffSpace (sp62) :=
  propLogic14 _ _ fact921 («conditional_rule.countable-power-functionally-hausdorff» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : RegularSpace (sp62) :=
  propLogic14 _ _ fact924 («conditional_rule.countable-power-regular» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : CompletelyRegularSpace (sp62) :=
  propLogic14 _ _ fact920 («conditional_rule.countable-power-completely-regular» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : CompactSpace (sp62) :=
  propLogic14 _ _ fact929 («conditional_rule.countable-power-compact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : NormalSpace (sp62) :=
  propLogic6 _ _ _ fact2554 fact2549 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic32 _ _ fact936 («conditional_rule.countable-power-completely-normal» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic32 _ _ fact965 («conditional_rule.countable-power-perfectly-normal» (X := (sp66)))

private theorem fact2558 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.RationalSequence) :=
    TopologyByExample.RationalSequence.not_pseudocompactSpace

private theorem fact2559 : ¬(CountablyCompactSpace TopologyByExample.RationalSequence) :=
  propLogic0 _ _ fact2558 (fun _ ↦ «conditional_rule.countably-compact-implies-pseudocompact» (X :=
    (TopologyByExample.RationalSequence)))

private theorem fact2560 : ¬(CompactSpace TopologyByExample.RationalSequence) :=
  propLogic0 _ _ fact2559 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(DiscreteTopology (sp66)) :=
  propLogic32 _ _ fact2560 («conditional_rule.one-point-compactification-not-discrete» (X :=
    (TopologyByExample.RationalSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(PreconnectedSpace (sp66)) :=
  propLogic38 _ _ _ fact943 fact2561 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(PreconnectedSpace (sp62)) :=
  propLogic13 _ _ fact2562 («conditional_rule.countable-power-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  propLogic1 _ _ fact2562 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  propLogic13 _ _ fact2564 («conditional_rule.countable-power-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2565 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(LocallyConnectedSpace (sp62)) :=
  propLogic20 _ _ _ fact2562 («conditional_rule.countable-power-locally-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic19 _ _ _ fact2564 («conditional_rule.countable-power-locally-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2568 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact2563 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic1 _ _ fact2570 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  propLogic13 _ _ fact2535 («conditional_rule.countable-power-strongly-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : TopologyByExample.TotallyPathDisconnectedSpace (sp62) :=
  propLogic14 _ _ fact944 («conditional_rule.countable-power-totally-path-disconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : TotallyDisconnectedSpace (sp62) :=
  propLogic14 _ _ fact943 («conditional_rule.countable-power-totally-disconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : TotallySeparatedSpace (sp62) :=
  propLogic14 _ _ fact1165 («conditional_rule.countable-power-totally-separated» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ZeroDimensionalSpace (sp62) :=
  propLogic14 _ _ fact1164 («conditional_rule.countable-power-zero-dimensional» (X := (sp66)))

private theorem fact2577 : ¬(Subsingleton (sp66)) :=
  propLogic1 _ _ fact2561 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic16 _ _ fact2577 («conditional_rule.countable-power-scattered» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(DiscreteTopology (sp62)) :=
  propLogic16 _ _ fact2577 («conditional_rule.countable-power-discrete» (X := (sp66)))

private theorem fact2580 : ¬(FirstCountableTopology (sp66)) :=
    TopologyByExample.RationalSequence.not_firstCountableTopology_onePoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic1 _ _ fact2580 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic13 _ _ fact2581 («conditional_rule.countable-power-metrizable» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic0 _ _ fact2581 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic13 _ _ fact2583 («conditional_rule.countable-power-completely-metrizable» (X := (sp66)))

private theorem fact2585 : SigmaCompactSpace (sp62) :=
  propLogic15 _ _ fact929 («conditional_rule.countable-power-sigma-compact» (X := (sp66)))

private theorem fact2586 : TopologyByExample.MetacompactSpace (sp62) :=
  propLogic5 _ _ _ fact2585 fact2549 (fun _ _ ↦
    «conditional_rule.sigma-compact-t2-implies-metacompact» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic3 _ _ fact2586 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ParacompactSpace (sp62) :=
  propLogic4 _ _ fact2554 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : T0Space (sp49) :=
  propLogic178 _ _ Shared03.fact1029 Shared03.fact1029 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(T1Space (sp49)) :=
  propLogic179 _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(T2Space (sp49)) :=
  propLogic179 _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(T25Space (sp49)) :=
  propLogic179 _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(RegularSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : NormalSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1037 Shared03.fact1037 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(PreconnectedSpace (sp49)) :=
  have _h5472 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h5473 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h5476 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h5477 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.PosetTwoZeros))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact2600 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : LocallyConnectedSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1035 Shared03.fact1035 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : LocallyPathConnectedSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1036 Shared03.fact1036
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact2599 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic8 _ _ _ fact2602 fact2600 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h5492 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  have _h5493 : Nonempty TopologyByExample.PosetTwoZeros := condition1407
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : TopologyByExample.ScatteredSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1006 Shared03.fact1006 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(DiscreteTopology (sp49)) :=
  propLogic179 _ _ Shared03.fact1027 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic179 _ _ Shared03.fact1015 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1025 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.PosetTwoZeros)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : CompactSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1011 Shared03.fact1011 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ParacompactSpace (sp49) :=
  propLogic178 _ _ Shared03.fact1038 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.PosetTwoZeros)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact2619 : TopologyByExample.HasClosedPoint (sp5) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

private theorem fact2620 : TopologyByExample.HasClosedPoint TopologyByExample.Pseudocircle :=
  have _h5522 : Nonempty TopologyByExample.Pseudocircle := condition1055
  propLogic6 _ _ _ fact1095 fact1052 (fun _ _ ↦
    «conditional_rule.compact-t0-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : T0Space (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact902 fact1052
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : T0Space (sp0) :=
  propLogic72 _ _ _ _ _ fact2619 Shared02.fact852 fact2621 Shared02.fact869
    («conditional_rule.wedge-t0» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

private theorem fact2623 : Countable (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)) :=
  propLogic14 _ _ Shared03.fact499 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2624 : Countable (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))) :=
  propLogic14 _ _ fact2623 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

private theorem fact2625 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))

private theorem fact2626 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))) :=
  propLogic13 _ _ Shared03.fact498 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2627 : ¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic13 _ _ fact2626 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

private theorem fact2628 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic1 _ _ fact2627 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2629 : ¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic106 _ _ _ _ fact2624 fact2625 fact2628 (fun _ _ _ ↦
    «conditional_rule.countable-t1-normal-implies-perfectly-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ¬(T1Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2629 («conditional_rule.wedge-t1» (X :=
    (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2631 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

private theorem fact2632 : ¬(TopologyByExample.SemiregularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))) :=
  propLogic32 _ _ Shared03.fact485 («conditional_rule.open-extension-semiregular-subspace» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2633 : ¬(TopologyByExample.SemiregularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic32 _ _ fact2632 («conditional_rule.open-extension-semiregular-subspace» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

private theorem fact2634 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic0 _ _ fact2633 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2635 : ¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic39 _ _ _ fact2631 fact2634 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(T2Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2635 («conditional_rule.wedge-t2» (X :=
    (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2637 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic1 _ _ fact2635 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(T25Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2637 («conditional_rule.wedge-urysohn» (X :=
    (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2639 : ¬(Finite TopologyByExample.IrregularLattice) :=
  propLogic1 _ _ Shared03.fact484 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2640 : ¬(Finite (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))) :=
  propLogic13 _ _ fact2639 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2641 : ¬(Finite (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic13 _ _ fact2640 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

private theorem fact2642 : ¬(Subsingleton (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic1 _ _ fact2641 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2643 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))) :=
  propLogic12 _ _ _ Shared02.fact866 fact2642 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact2619 Shared02.fact852 fact2643
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(RegularSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2634 («conditional_rule.wedge-regular» (X :=
    (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2646 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic0 _ _ fact2634 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact2619 Shared02.fact852 fact2646
    («conditional_rule.wedge-completely-regular» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(NormalSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact885 fact2620 fact1062 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) (Y :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(NormalSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2619 Shared02.fact852 fact2648 («conditional_rule.wedge-normal» (X :=
    (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact2619 Shared02.fact852 fact2627
    («conditional_rule.wedge-completely-normal» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2628
    («conditional_rule.wedge-perfectly-normal» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : PreconnectedSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact881 fact1067
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : PreconnectedSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact2619 Shared02.fact852 fact2652 Shared02.fact849
    («conditional_rule.wedge-connected» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact897 fact1071
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

private theorem fact2655 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact2619 Shared02.fact852 fact2654 fact2655
    («conditional_rule.wedge-path-connected» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

private theorem fact2657 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic8 _ _ _ Shared02.fact865 fact2642 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact2619 Shared02.fact852 fact2657 («conditional_rule.wedge-arc-connected»
    (X := (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 Shared02.fact861
    («conditional_rule.wedge-locally-connected» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

private theorem fact2660 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))) :=
  propLogic13 _ _ Shared03.fact510 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2661 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic13 _ _ fact2660 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2661
    («conditional_rule.wedge-locally-path-connected» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2663 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))) :=
  propLogic129 _ _ _ Shared03.fact507 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.IrregularLattice)))

private theorem fact2664 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))) :=
  propLogic129 _ _ _ fact2663 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2664
    («conditional_rule.wedge-locally-arc-connected» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2666 : ¬(TopologyByExample.UltraconnectedSpace TopologyByExample.Pseudocircle)
    :=
  propLogic1 _ _ fact1062 (fun _ ↦ «conditional_rule.ultraconnected-implies-normal» (X :=
    (TopologyByExample.Pseudocircle)))

private theorem fact2667 : ¬(TopologyByExample.UltraconnectedSpace (sp5)) :=
  propLogic74 _ _ _ _ _ Shared03.fact885 fact2620 fact2666 («conditional_rule.wedge-ultraconnected»
    (X := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) (Y :=
    (TopologyByExample.Pseudocircle)))

private theorem fact2668 : ¬(TopologyByExample.UltraconnectedSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact2619 Shared02.fact852 fact2667 («conditional_rule.wedge-ultraconnected»
    (X := (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic141 _ _ _ _ fact2656 fact2662 fact2668 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp0)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic175 _ _ _ _ fact2630 fact2669 fact2650 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp0)) (h1
    := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : TopologyByExample.StronglyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact900 fact1087
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : TopologyByExample.StronglyConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact2619 Shared02.fact852 fact2671 Shared02.fact866
    («conditional_rule.wedge-strongly-connected» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2673 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))) :=
  propLogic48 _ _ _ fact2655 fact2642 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2673
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2675 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic0 _ _ Shared02.fact861 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2676 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic9 _ _ _ Shared02.fact849 fact2675 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2676
    («conditional_rule.wedge-totally-disconnected» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2678 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic1 _ _ fact2635 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2678
    («conditional_rule.wedge-totally-separated» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

private theorem fact2680 : ¬(IndiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic0 _ _ fact2661 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2681 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic9 _ _ _ Shared02.fact849 fact2680 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2681
    («conditional_rule.wedge-zero-dimensional» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : TopologyByExample.ScatteredSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact870 fact1074
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : TopologyByExample.ScatteredSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact2619 Shared02.fact852 fact2683 Shared02.fact865
    («conditional_rule.wedge-scattered» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : ¬(DiscreteTopology (sp0)) :=
  propLogic71 _ _ _ _ _ fact2619 Shared02.fact852 fact2675 («conditional_rule.wedge-discrete» (X :=
    (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2686 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic0 _ _ fact2634 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact2619 Shared02.fact852 fact2686 («conditional_rule.wedge-metrizable» (X
    := (sp5)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2688 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))) :=
  propLogic0 _ _ fact2686 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact2619 Shared02.fact852 fact2688
    («conditional_rule.wedge-completely-metrizable» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2690 : CountablyCompactSpace TopologyByExample.Pseudocircle :=
  propLogic4 _ _ fact1095 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.Pseudocircle)))

private theorem fact2691 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.Pseudocircle :=
  propLogic4 _ _ fact2690 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Pseudocircle :=
  propLogic3 _ _ fact2691 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact883 fact2692
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : TopologyByExample.CountablyMetacompactSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact2619 Shared02.fact852 fact2693 Shared02.fact851
    («conditional_rule.wedge-countably-metacompact» (X := (sp5)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : CompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact875 fact1095
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : CompactSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact2619 Shared02.fact852 fact2695 Shared02.fact848
    («conditional_rule.wedge-compact» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ParacompactSpace TopologyByExample.Pseudocircle :=
  propLogic4 _ _ fact1095 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ParacompactSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact896 fact2697
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ParacompactSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact2619 Shared02.fact852 fact2698 Shared02.fact862
    («conditional_rule.wedge-paracompact» (X := (sp5)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(T1Space (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact903 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) (Y :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ¬(T2Space (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact904 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) (Y :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(T25Space (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact908
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact884
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(RegularSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact899
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact880
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact879
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact898
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact874
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : LocallyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact892 fact1116
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact893
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact890
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic8 _ _ _ fact2709 fact2710 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic175 _ _ _ _ fact2700 fact2712 fact2706 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp5)) (h1
    := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact906
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact905
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact907
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact909
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(DiscreteTopology (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact872
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic73 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact894
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic114 _ _ _ _ _ Shared03.fact885 fact2620 Shared03.fact876
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) (Y := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TotallyDisconnectedSpace TopologyByExample.Pseudocircle) :=
  propLogic9 _ _ _ fact1067 fact1083 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : ¬(T1Space TopologyByExample.Pseudocircle) :=
  propLogic11 _ _ _ fact1074 fact2721 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : ¬(T2Space TopologyByExample.Pseudocircle) :=
  propLogic9 _ _ _ fact1095 fact1062 (fun _ _ ↦ «conditional_rule.compact-t2-implies-normal» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : ¬(T25Space TopologyByExample.Pseudocircle) :=
  propLogic1 _ _ fact2723 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Pseudocircle) :=
  propLogic12 _ _ _ fact1087 fact1083 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.Pseudocircle)))

private theorem fact2726 : ¬(TopologyByExample.SemiregularSpace TopologyByExample.Pseudocircle) :=
    TopologyByExample.Pseudocircle.not_semiregularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(RegularSpace TopologyByExample.Pseudocircle) :=
  propLogic0 _ _ fact2726 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(CompletelyRegularSpace TopologyByExample.Pseudocircle) :=
  propLogic0 _ _ fact2727 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(PerfectlyNormalSpace TopologyByExample.Pseudocircle) :=
  propLogic1 _ _ fact1064 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Pseudocircle) :=
  propLogic8 _ _ _ fact1074 fact1083 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.Pseudocircle)))

private theorem fact2731 : ¬(PreirreducibleSpace TopologyByExample.Pseudocircle) :=
    TopologyByExample.Pseudocircle.not_preirreducibleSpace

private theorem fact2732 : ¬(ExtremallyDisconnected TopologyByExample.Pseudocircle) :=
  propLogic66 _ _ _ fact1067 fact2731 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(DiscreteTopology TopologyByExample.Pseudocircle) :=
  propLogic0 _ _ fact2732 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X
    := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Pseudocircle) :=
  propLogic39 _ _ _ fact1074 fact2733 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Pseudocircle) :=
  propLogic1 _ _ fact1082 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Pseudocircle) :=
  propLogic10 _ _ _ fact1070 fact2733 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : ¬(TotallySeparatedSpace TopologyByExample.Pseudocircle) :=
  propLogic1 _ _ fact2723 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.Pseudocircle)))

private theorem fact2738 : ¬(IndiscreteTopology TopologyByExample.Pseudocircle) :=
  propLogic1 _ _ fact2731 (fun _ ↦ «conditional_rule.indiscrete-implies-hyperconnected» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(ZeroDimensionalSpace TopologyByExample.Pseudocircle) :=
  propLogic9 _ _ _ fact1067 fact2738 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.Pseudocircle) :=
  propLogic0 _ _ fact2727 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Pseudocircle) :=
  propLogic0 _ _ fact2740 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.Pseudocircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic8 _ _ _ fact942 fact2577 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1901 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic86 _ _ _ _ fact929 fact914 fact2577 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact2744 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : T0Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1119 Shared02.fact1055
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : T1Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1105 Shared02.fact1038
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : T2Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1104 Shared02.fact1046
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : T25Space (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1123 Shared02.fact1057
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : TopologyByExample.FunctionallyHausdorffSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1103 Shared02.fact1036
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : RegularSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1091 Shared02.fact1027
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : CompletelyRegularSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1092 Shared02.fact1028
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : NormalSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1111 Shared02.fact1047
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : CompletelyNormalSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1090 Shared02.fact1026
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : PerfectlyNormalSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1096 Shared02.fact1025
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : PreconnectedSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1094 Shared02.fact1029
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1050
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 fact2054
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1032
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1043
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1045
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h5801 : Nontrivial TopologyByExample.PseudoArcConstruction.Space := condition2059
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1094 Shared02.fact1029
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact2762 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1054
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1051
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1056
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1058
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1052
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : ¬(DiscreteTopology (sp25)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared02.fact1033
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : TopologicalSpace.MetrizableSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1086 Shared02.fact1022
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : TopologicalSpace.IsCompletelyMetrizableSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1088 Shared02.fact1024
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1098 Shared02.fact1031
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : CompactSpace (sp25) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1085 Shared02.fact1021
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ParacompactSpace (sp25) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared02.fact1040 Shared01.fact1112 Shared02.fact1048
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.PseudoArcConstruction.Space)))
-- 100000000000000000000000000000: sum(integer-broom, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1 : (T0Space ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))
    ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(T2Space ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane))))
    ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6, fact7,
    fact8, fact9, fact12, fact13, fact14, fact15, fact16, fact17, fact18, fact19, fact20, fact21,
    fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29, fact30, fact31⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1 : Core.studyRow ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.RadialPlane)) = (fun i ↦ (1 : Nat).testBit i.val) :=
  Core.mk_realises 1 (dec_true fact0) (dec_false fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_false fact12) (dec_false fact13) (dec_false fact14) (dec_false fact15)
    (dec_false fact16) (dec_false fact17) (dec_false fact18) (dec_false fact19) (dec_false fact20)
    (dec_false fact21) (dec_false fact22) (dec_false fact23) (dec_false fact24) (dec_false fact25)
    (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29) (dec_false fact30)
    (dec_false fact31)

/-- Existence of the indicated topological profile. -/
theorem existsRow1 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.RadialPlane)), inferInstance, realises1⟩
-- 100000000011000000000000000000: wedge(integer-broom, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness39 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)))) := ⟨fact32, fact33, fact34,
    fact35, fact36, fact37, fact38, fact39, fact40, fact41, fact42, fact43, fact44, fact45, fact46,
    fact47, fact49, fact52, fact48, fact53, fact54, fact55, fact56, fact57, fact58, fact59, fact60,
    fact61, fact62, fact63⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises39 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RadialPlane)) = (fun i ↦ (3073 :
    Nat).testBit i.val) :=
  Core.mk_realises 3073 (dec_true fact32) (dec_false fact33) (dec_false fact34) (dec_false fact35)
    (dec_false fact36) (dec_false fact37) (dec_false fact38) (dec_false fact39) (dec_false fact40)
    (dec_false fact41) (dec_true fact42) (dec_true fact43) (dec_false fact44) (dec_false fact45)
    (dec_false fact46) (dec_false fact47) (dec_false fact49) (dec_false fact52) (dec_false fact48)
    (dec_false fact53) (dec_false fact54) (dec_false fact55) (dec_false fact56) (dec_false fact57)
    (dec_false fact58) (dec_false fact59) (dec_false fact60) (dec_false fact61) (dec_false fact62)
    (dec_false fact63)

/-- Existence of the indicated topological profile. -/
theorem existsRow39 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3073 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RadialPlane)), inferInstance, realises39⟩
-- 111110000011100000000000000000: wedge(radial-plane, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness54 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)))) := ⟨fact64, fact65, fact66,
    fact67, fact68, fact69, fact70, fact71, fact72, fact73, fact74, fact75, fact76, fact77, fact78,
    fact79, fact81, fact82, fact83, fact80, fact84, fact85, fact86, fact87, fact88, fact89, fact90,
    fact91, fact92, fact93⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises54 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.WarsawCircle)) = (fun i ↦ (7199 :
    Nat).testBit i.val) :=
  Core.mk_realises 7199 (dec_true fact64) (dec_true fact65) (dec_true fact66) (dec_true fact67)
    (dec_true fact68) (dec_false fact69) (dec_false fact70) (dec_false fact71) (dec_false fact72)
    (dec_false fact73) (dec_true fact74) (dec_true fact75) (dec_true fact76) (dec_false fact77)
    (dec_false fact78) (dec_false fact79) (dec_false fact81) (dec_false fact82) (dec_false fact83)
    (dec_false fact80) (dec_false fact84) (dec_false fact85) (dec_false fact86) (dec_false fact87)
    (dec_false fact88) (dec_false fact89) (dec_false fact90) (dec_false fact91) (dec_false fact92)
    (dec_false fact93)

/-- Existence of the indicated topological profile. -/
theorem existsRow54 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7199 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.WarsawCircle)), inferInstance, realises54⟩
-- 111000000000010000000000000000: sum(kirch-space, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness71 : (T0Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))) ∧
    (T1Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))) ∧ (T2Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))) ∧ (¬(T25Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) := ⟨fact94, fact95,
    fact96, fact97, fact98, fact99, fact100, fact101, fact102, fact103, fact105, fact106, fact107,
    fact108, fact109, fact110, fact111, fact113, fact114, fact112, fact115, fact116, fact117,
    fact118, fact119, fact120, fact121, fact122, fact123, fact124⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises71 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)) = (fun i ↦ (8199 : Nat).testBit i.val) :=
  Core.mk_realises 8199 (dec_true fact94) (dec_true fact95) (dec_true fact96) (dec_false fact97)
    (dec_false fact98) (dec_false fact99) (dec_false fact100) (dec_false fact101) (dec_false
    fact102) (dec_false fact103) (dec_false fact105) (dec_false fact106) (dec_false fact107)
    (dec_true fact108) (dec_false fact109) (dec_false fact110) (dec_false fact111) (dec_false
    fact113) (dec_false fact114) (dec_false fact112) (dec_false fact115) (dec_false fact116)
    (dec_false fact117) (dec_false fact118) (dec_false fact119) (dec_false fact120) (dec_false
    fact121) (dec_false fact122) (dec_false fact123) (dec_false fact124)

/-- Existence of the indicated topological profile. -/
theorem existsRow71 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8199 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)), inferInstance, realises71⟩
-- 111110000000010000000000000000: sum(long-circle, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness73 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane))) ∧ (T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane))) ∧ (T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane))) ∧ (¬(RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)))) := ⟨fact125, fact126,
    fact127, fact128, fact129, fact130, fact131, fact132, fact133, fact134, fact136, fact137,
    fact138, fact139, fact140, fact141, fact142, fact144, fact145, fact143, fact146, fact147,
    fact148, fact149, fact150, fact151, fact152, fact153, fact154, fact155⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises73 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RadialPlane)) = (fun i ↦ (8223 : Nat).testBit i.val) :=
  Core.mk_realises 8223 (dec_true fact125) (dec_true fact126) (dec_true fact127) (dec_true fact128)
    (dec_true fact129) (dec_false fact130) (dec_false fact131) (dec_false fact132) (dec_false
    fact133) (dec_false fact134) (dec_false fact136) (dec_false fact137) (dec_false fact138)
    (dec_true fact139) (dec_false fact140) (dec_false fact141) (dec_false fact142) (dec_false
    fact144) (dec_false fact145) (dec_false fact143) (dec_false fact146) (dec_false fact147)
    (dec_false fact148) (dec_false fact149) (dec_false fact150) (dec_false fact151) (dec_false
    fact152) (dec_false fact153) (dec_false fact154) (dec_false fact155)

/-- Existence of the indicated topological profile. -/
theorem existsRow73 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8223 :
    Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RadialPlane)), inferInstance,
    realises73⟩
-- 111000000010010000000000000000: wedge(kirch-space, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness90 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)))) := ⟨fact156, fact157,
    fact158, fact159, fact160, fact161, fact162, fact163, fact164, fact165, fact166, fact167,
    fact168, fact169, fact170, fact171, fact173, fact174, fact175, fact172, fact176, fact177,
    fact178, fact179, fact180, fact181, fact182, fact183, fact184, fact185⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises90 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RadialPlane)) = (fun i ↦ (9223 : Nat).testBit
    i.val) :=
  Core.mk_realises 9223 (dec_true fact156) (dec_true fact157) (dec_true fact158) (dec_false
    fact159) (dec_false fact160) (dec_false fact161) (dec_false fact162) (dec_false fact163)
    (dec_false fact164) (dec_false fact165) (dec_true fact166) (dec_false fact167) (dec_false
    fact168) (dec_true fact169) (dec_false fact170) (dec_false fact171) (dec_false fact173)
    (dec_false fact174) (dec_false fact175) (dec_false fact172) (dec_false fact176) (dec_false
    fact177) (dec_false fact178) (dec_false fact179) (dec_false fact180) (dec_false fact181)
    (dec_false fact182) (dec_false fact183) (dec_false fact184) (dec_false fact185)

/-- Existence of the indicated topological profile. -/
theorem existsRow90 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9223 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RadialPlane)), inferInstance, realises90⟩
-- 000000000011010000000000000000: wedge(radial-plane, indiscrete-tail-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness106 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))) :=
    ⟨fact186, fact187, fact188, fact189, fact190, fact191, fact192, fact193, fact194, fact195,
    fact196, fact197, fact198, fact199, fact200, fact201, fact202, fact203, fact204, fact205,
    fact206, fact207, fact208, fact209, fact210, fact211, fact212, fact213, fact214, fact215⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises106 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (11264 : Nat).testBit i.val) :=
  Core.mk_realises 11264 (dec_false fact186) (dec_false fact187) (dec_false fact188) (dec_false
    fact189) (dec_false fact190) (dec_false fact191) (dec_false fact192) (dec_false fact193)
    (dec_false fact194) (dec_false fact195) (dec_true fact196) (dec_true fact197) (dec_false
    fact198) (dec_true fact199) (dec_false fact200) (dec_false fact201) (dec_false fact202)
    (dec_false fact203) (dec_false fact204) (dec_false fact205) (dec_false fact206) (dec_false
    fact207) (dec_false fact208) (dec_false fact209) (dec_false fact210) (dec_false fact211)
    (dec_false fact212) (dec_false fact213) (dec_false fact214) (dec_false fact215)

/-- Existence of the indicated topological profile. -/
theorem existsRow106 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11264
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))),
    inferInstance, realises106⟩
-- 111000000011110000000000000000: uniform-cone(sum(kirch-space, radial-plane))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness120 : (T0Space (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (T1Space (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧ (T2Space
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))))) ∧ (¬(ParacompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RadialPlane))))) := ⟨fact216, fact217,
    fact218, fact219, fact220, fact221, fact222, fact223, fact224, fact225, fact227, fact226,
    fact228, fact229, fact230, fact231, fact233, fact234, fact235, fact237, fact240, fact241,
    fact242, fact243, fact239, fact238, fact244, fact245, fact246, fact247⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises120 : Core.studyRow (TopologyByExample.UniformCone ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.RadialPlane))) = (fun i ↦ (15367 : Nat).testBit i.val) :=
  Core.mk_realises 15367 (dec_true fact216) (dec_true fact217) (dec_true fact218) (dec_false
    fact219) (dec_false fact220) (dec_false fact221) (dec_false fact222) (dec_false fact223)
    (dec_false fact224) (dec_false fact225) (dec_true fact227) (dec_true fact226) (dec_true
    fact228) (dec_true fact229) (dec_false fact230) (dec_false fact231) (dec_false fact233)
    (dec_false fact234) (dec_false fact235) (dec_false fact237) (dec_false fact240) (dec_false
    fact241) (dec_false fact242) (dec_false fact243) (dec_false fact239) (dec_false fact238)
    (dec_false fact244) (dec_false fact245) (dec_false fact246) (dec_false fact247)

/-- Existence of the indicated topological profile. -/
theorem existsRow120 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15367
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RadialPlane))), inferInstance, realises120⟩
-- 111110000011110000000000000000: wedge(long-circle, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness122 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)))) := ⟨fact248,
    fact249, fact250, fact251, fact252, fact253, fact254, fact255, fact256, fact257, fact258,
    fact259, fact260, fact261, fact262, fact263, fact265, fact266, fact267, fact268, fact269,
    fact270, fact271, fact272, fact273, fact274, fact275, fact276, fact277, fact278⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises122 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RadialPlane)) = (fun i ↦ (15391 :
    Nat).testBit i.val) :=
  Core.mk_realises 15391 (dec_true fact248) (dec_true fact249) (dec_true fact250) (dec_true
    fact251) (dec_true fact252) (dec_false fact253) (dec_false fact254) (dec_false fact255)
    (dec_false fact256) (dec_false fact257) (dec_true fact258) (dec_true fact259) (dec_true
    fact260) (dec_true fact261) (dec_false fact262) (dec_false fact263) (dec_false fact265)
    (dec_false fact266) (dec_false fact267) (dec_false fact268) (dec_false fact269) (dec_false
    fact270) (dec_false fact271) (dec_false fact272) (dec_false fact273) (dec_false fact274)
    (dec_false fact275) (dec_false fact276) (dec_false fact277) (dec_false fact278)

/-- Existence of the indicated topological profile. -/
theorem existsRow122 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15391
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RadialPlane)), inferInstance, realises122⟩
-- 000000000000011000000000000000: sum(radial-plane, indiscrete-loop-blowup(radial-plane))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness136 : (¬(T0Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧ (¬(T1Space
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(T2Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧ (¬(T25Space
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(RegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧ (¬(NormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (LocallyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) ∧ (¬(CompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))))) := ⟨fact280, fact282, fact286, fact288, fact290, fact292,
    fact294, fact296, fact298, fact300, fact302, fact303, fact304, fact306, fact307, fact308,
    fact309, fact310, fact311, fact313, fact315, fact317, fact319, fact321, fact325, fact327,
    fact329, fact331, fact333, fact335⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises136 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))) = (fun i ↦ (24576 :
    Nat).testBit i.val) :=
  Core.mk_realises 24576 (dec_false fact280) (dec_false fact282) (dec_false fact286) (dec_false
    fact288) (dec_false fact290) (dec_false fact292) (dec_false fact294) (dec_false fact296)
    (dec_false fact298) (dec_false fact300) (dec_false fact302) (dec_false fact303) (dec_false
    fact304) (dec_true fact306) (dec_true fact307) (dec_false fact308) (dec_false fact309)
    (dec_false fact310) (dec_false fact311) (dec_false fact313) (dec_false fact315) (dec_false
    fact317) (dec_false fact319) (dec_false fact321) (dec_false fact325) (dec_false fact327)
    (dec_false fact329) (dec_false fact331) (dec_false fact333) (dec_false fact335)

/-- Existence of the indicated topological profile. -/
theorem existsRow136 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24576
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))), inferInstance, realises136⟩
-- 100000000000011000000000000000: sum(khalimsky-line, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness137 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)))) := ⟨fact336, fact337,
    fact338, fact339, fact340, fact341, fact342, fact343, fact344, fact345, fact347, fact348,
    fact349, fact350, fact351, fact352, fact353, fact354, fact355, fact356, fact357, fact358,
    fact359, fact360, fact361, fact362, fact363, fact364, fact365, fact366⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises137 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.RadialPlane)) = (fun i ↦ (24577 : Nat).testBit i.val) :=
  Core.mk_realises 24577 (dec_true fact336) (dec_false fact337) (dec_false fact338) (dec_false
    fact339) (dec_false fact340) (dec_false fact341) (dec_false fact342) (dec_false fact343)
    (dec_false fact344) (dec_false fact345) (dec_false fact347) (dec_false fact348) (dec_false
    fact349) (dec_true fact350) (dec_true fact351) (dec_false fact352) (dec_false fact353)
    (dec_false fact354) (dec_false fact355) (dec_false fact356) (dec_false fact357) (dec_false
    fact358) (dec_false fact359) (dec_false fact360) (dec_false fact361) (dec_false fact362)
    (dec_false fact363) (dec_false fact364) (dec_false fact365) (dec_false fact366)

/-- Existence of the indicated topological profile. -/
theorem existsRow137 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24577
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.RadialPlane)), inferInstance,
    realises137⟩
-- 000000000011011000000000000000: indiscrete-tail-blowup(radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness147 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)))) := ⟨fact367,
    fact368, fact371, fact372, fact373, fact374, fact375, fact376, fact377, fact378, fact379,
    fact369, fact370, fact380, fact381, fact382, fact383, fact384, fact385, fact386, fact387,
    fact388, fact389, fact390, fact392, fact393, fact394, fact395, fact396, fact397⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises147 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RadialPlane)) = (fun i ↦ (27648 : Nat).testBit i.val) :=
  Core.mk_realises 27648 (dec_false fact367) (dec_false fact368) (dec_false fact371) (dec_false
    fact372) (dec_false fact373) (dec_false fact374) (dec_false fact375) (dec_false fact376)
    (dec_false fact377) (dec_false fact378) (dec_true fact379) (dec_true fact369) (dec_false
    fact370) (dec_true fact380) (dec_true fact381) (dec_false fact382) (dec_false fact383)
    (dec_false fact384) (dec_false fact385) (dec_false fact386) (dec_false fact387) (dec_false
    fact388) (dec_false fact389) (dec_false fact390) (dec_false fact392) (dec_false fact393)
    (dec_false fact394) (dec_false fact395) (dec_false fact396) (dec_false fact397)

/-- Existence of the indicated topological profile. -/
theorem existsRow147 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27648
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RadialPlane)), inferInstance,
    realises147⟩
-- 000000000011111000000000000000: indiscrete-loop-blowup(radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness158 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)))) := ⟨fact279,
    fact281, fact285, fact287, fact289, fact291, fact293, fact295, fact297, fact299, fact398,
    fact399, fact400, fact305, fact283, fact284, fact401, fact402, fact403, fact312, fact314,
    fact316, fact318, fact320, fact324, fact326, fact328, fact330, fact332, fact334⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises158 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RadialPlane)) = (fun i ↦ (31744 : Nat).testBit i.val) :=
  Core.mk_realises 31744 (dec_false fact279) (dec_false fact281) (dec_false fact285) (dec_false
    fact287) (dec_false fact289) (dec_false fact291) (dec_false fact293) (dec_false fact295)
    (dec_false fact297) (dec_false fact299) (dec_true fact398) (dec_true fact399) (dec_true
    fact400) (dec_true fact305) (dec_true fact283) (dec_false fact284) (dec_false fact401)
    (dec_false fact402) (dec_false fact403) (dec_false fact312) (dec_false fact314) (dec_false
    fact316) (dec_false fact318) (dec_false fact320) (dec_false fact324) (dec_false fact326)
    (dec_false fact328) (dec_false fact330) (dec_false fact332) (dec_false fact334)

/-- Existence of the indicated topological profile. -/
theorem existsRow158 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31744
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RadialPlane)), inferInstance,
    realises158⟩
-- 000000000000011100000000000000: sum(double-pointed-reals, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness169 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane))) ∧ (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RadialPlane)))) := ⟨fact404, fact405, fact406, fact407, fact408, fact409,
    fact410, fact411, fact412, fact413, fact417, fact418, fact419, fact420, fact421, fact422,
    fact423, fact425, fact426, fact427, fact428, fact429, fact430, fact431, fact432, fact433,
    fact434, fact435, fact436, fact437⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises169 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane))
    = (fun i ↦ (57344 : Nat).testBit i.val) :=
  Core.mk_realises 57344 (dec_false fact404) (dec_false fact405) (dec_false fact406) (dec_false
    fact407) (dec_false fact408) (dec_false fact409) (dec_false fact410) (dec_false fact411)
    (dec_false fact412) (dec_false fact413) (dec_false fact417) (dec_false fact418) (dec_false
    fact419) (dec_true fact420) (dec_true fact421) (dec_true fact422) (dec_false fact423)
    (dec_false fact425) (dec_false fact426) (dec_false fact427) (dec_false fact428) (dec_false
    fact429) (dec_false fact430) (dec_false fact431) (dec_false fact432) (dec_false fact433)
    (dec_false fact434) (dec_false fact435) (dec_false fact436) (dec_false fact437)

/-- Existence of the indicated topological profile. -/
theorem existsRow169 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57344
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RadialPlane)), inferInstance, realises169⟩
-- 111110000000011100000000000000: sum(radial-plane, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness174 : (T0Space ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))
    ∧ (T1Space ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane))) ∧ (T2Space
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane))) ∧ (T25Space
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane))) ∧ (¬(RegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (LocallyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)))) := ⟨fact438, fact439, fact440, fact441, fact442, fact443,
    fact444, fact445, fact446, fact447, fact448, fact449, fact450, fact451, fact452, fact453,
    fact454, fact456, fact457, fact455, fact458, fact459, fact460, fact461, fact462, fact463,
    fact464, fact465, fact466, fact467⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises174 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RadialPlane)) = (fun i ↦ (57375 : Nat).testBit i.val) :=
  Core.mk_realises 57375 (dec_true fact438) (dec_true fact439) (dec_true fact440) (dec_true
    fact441) (dec_true fact442) (dec_false fact443) (dec_false fact444) (dec_false fact445)
    (dec_false fact446) (dec_false fact447) (dec_false fact448) (dec_false fact449) (dec_false
    fact450) (dec_true fact451) (dec_true fact452) (dec_true fact453) (dec_false fact454)
    (dec_false fact456) (dec_false fact457) (dec_false fact455) (dec_false fact458) (dec_false
    fact459) (dec_false fact460) (dec_false fact461) (dec_false fact462) (dec_false fact463)
    (dec_false fact464) (dec_false fact465) (dec_false fact466) (dec_false fact467)

/-- Existence of the indicated topological profile. -/
theorem existsRow174 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57375
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RadialPlane)), inferInstance, realises174⟩
-- 000000010000011100000000000000: sum(double-pointed-reals, ray-extension-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness180 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(RegularSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (LocallyConnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc))) ∧
    (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(DiscreteTopology ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)))) := ⟨fact468, fact469, fact470, fact471, fact472,
    fact479, fact482, fact484, fact485, fact486, fact488, fact489, fact490, fact494, fact495,
    fact496, fact497, fact499, fact500, fact501, fact502, fact503, fact504, fact505, fact506,
    fact507, fact508, fact510, fact511, fact514⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises180 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RayExtensionRudinArc)) = (fun i ↦ (57472 : Nat).testBit i.val) :=
  Core.mk_realises 57472 (dec_false fact468) (dec_false fact469) (dec_false fact470) (dec_false
    fact471) (dec_false fact472) (dec_false fact479) (dec_false fact482) (dec_true fact484)
    (dec_false fact485) (dec_false fact486) (dec_false fact488) (dec_false fact489) (dec_false
    fact490) (dec_true fact494) (dec_true fact495) (dec_true fact496) (dec_false fact497)
    (dec_false fact499) (dec_false fact500) (dec_false fact501) (dec_false fact502) (dec_false
    fact503) (dec_false fact504) (dec_false fact505) (dec_false fact506) (dec_false fact507)
    (dec_false fact508) (dec_false fact510) (dec_false fact511) (dec_false fact514)

/-- Existence of the indicated topological profile. -/
theorem existsRow180 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57472
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RayExtensionRudinArc)), inferInstance,
    realises180⟩
-- 111110000011111100000000000000: radial-plane

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness196 : (T0Space TopologyByExample.RadialPlane) ∧ (T1Space
    TopologyByExample.RadialPlane) ∧ (T2Space TopologyByExample.RadialPlane) ∧ (T25Space
    TopologyByExample.RadialPlane) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RadialPlane) ∧ (¬(RegularSpace TopologyByExample.RadialPlane)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.RadialPlane)) ∧ (¬(NormalSpace
    TopologyByExample.RadialPlane)) ∧ (¬(CompletelyNormalSpace TopologyByExample.RadialPlane)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.RadialPlane)) ∧ (PreconnectedSpace
    TopologyByExample.RadialPlane) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RadialPlane) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.RadialPlane) ∧ (LocallyConnectedSpace TopologyByExample.RadialPlane) ∧
    (LocallyPathConnectedSpace TopologyByExample.RadialPlane) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.RadialPlane) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.RadialPlane)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.RadialPlane)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.RadialPlane)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.RadialPlane)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.RadialPlane)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RadialPlane)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.RadialPlane)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.RadialPlane)) ∧ (¬(DiscreteTopology
    TopologyByExample.RadialPlane)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RadialPlane)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RadialPlane)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RadialPlane)) ∧ (¬(CompactSpace TopologyByExample.RadialPlane)) ∧
    (¬(ParacompactSpace TopologyByExample.RadialPlane)) := ⟨Shared01.fact931, Shared01.fact920,
    Shared01.fact919, Shared01.fact918, Shared01.fact917, Shared01.fact905, Shared01.fact911,
    Shared01.fact909, Shared01.fact910, Shared01.fact928, Shared01.fact912, Shared01.fact897,
    Shared01.fact896, Shared01.fact926, Shared01.fact925, Shared01.fact924, Shared01.fact900,
    Shared01.fact923, Shared01.fact899, Shared01.fact933, Shared01.fact932, Shared01.fact934,
    Shared01.fact935, Shared01.fact929, Shared01.fact915, Shared01.fact906, Shared01.fact907,
    Shared01.fact913, Shared01.fact903, Shared01.fact927⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises196 : Core.studyRow (TopologyByExample.RadialPlane) = (fun i ↦ (64543 :
    Nat).testBit i.val) :=
  Core.mk_realises 64543 (dec_true Shared01.fact931) (dec_true Shared01.fact920) (dec_true
    Shared01.fact919) (dec_true Shared01.fact918) (dec_true Shared01.fact917) (dec_false
    Shared01.fact905) (dec_false Shared01.fact911) (dec_false Shared01.fact909) (dec_false
    Shared01.fact910) (dec_false Shared01.fact928) (dec_true Shared01.fact912) (dec_true
    Shared01.fact897) (dec_true Shared01.fact896) (dec_true Shared01.fact926) (dec_true
    Shared01.fact925) (dec_true Shared01.fact924) (dec_false Shared01.fact900) (dec_false
    Shared01.fact923) (dec_false Shared01.fact899) (dec_false Shared01.fact933) (dec_false
    Shared01.fact932) (dec_false Shared01.fact934) (dec_false Shared01.fact935) (dec_false
    Shared01.fact929) (dec_false Shared01.fact915) (dec_false Shared01.fact906) (dec_false
    Shared01.fact907) (dec_false Shared01.fact913) (dec_false Shared01.fact903) (dec_false
    Shared01.fact927)

/-- Existence of the indicated topological profile. -/
theorem existsRow196 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64543
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RadialPlane), inferInstance, realises196⟩
-- 000000011011100000100000000000: product(indiscrete-pair, ray-extension-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness237 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(T25Space ((WithTopology
    Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb))) ∧
    (TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb))) ∧ (¬(LocallyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionComb)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)))) := ⟨fact516, fact517, fact518,
    fact519, fact520, fact527, fact534, fact537, fact538, fact542, fact545, fact546, fact549,
    fact550, fact551, fact552, fact553, fact554, fact555, fact556, fact557, fact558, fact560,
    fact561, fact562, fact563, fact564, fact565, fact568, fact570⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises237 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb))
    = (fun i ↦ (269696 : Nat).testBit i.val) :=
  Core.mk_realises 269696 (dec_false fact516) (dec_false fact517) (dec_false fact518) (dec_false
    fact519) (dec_false fact520) (dec_false fact527) (dec_false fact534) (dec_true fact537)
    (dec_true fact538) (dec_false fact542) (dec_true fact545) (dec_true fact546) (dec_true fact549)
    (dec_false fact550) (dec_false fact551) (dec_false fact552) (dec_false fact553) (dec_false
    fact554) (dec_true fact555) (dec_false fact556) (dec_false fact557) (dec_false fact558)
    (dec_false fact560) (dec_false fact561) (dec_false fact562) (dec_false fact563) (dec_false
    fact564) (dec_false fact565) (dec_false fact568) (dec_false fact570)

/-- Existence of the indicated topological profile. -/
theorem existsRow237 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269696
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionComb)), inferInstance, realises237⟩
-- 100000011011100000100000000000: ray-extension-comb

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness238 : (T0Space TopologyByExample.RayExtensionComb) ∧ (¬(T1Space
    TopologyByExample.RayExtensionComb)) ∧ (¬(T2Space TopologyByExample.RayExtensionComb)) ∧
    (¬(T25Space TopologyByExample.RayExtensionComb)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RayExtensionComb)) ∧
    (¬(RegularSpace TopologyByExample.RayExtensionComb)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.RayExtensionComb)) ∧ (NormalSpace TopologyByExample.RayExtensionComb) ∧
    (CompletelyNormalSpace TopologyByExample.RayExtensionComb) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RayExtensionComb)) ∧ (PreconnectedSpace TopologyByExample.RayExtensionComb) ∧
    (TopologyByExample.PathPreconnectedSpace TopologyByExample.RayExtensionComb) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.RayExtensionComb) ∧
    (¬(LocallyConnectedSpace TopologyByExample.RayExtensionComb)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RayExtensionComb)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RayExtensionComb) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RayExtensionComb)) ∧ (¬(DiscreteTopology TopologyByExample.RayExtensionComb))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.RayExtensionComb)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.RayExtensionComb)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.RayExtensionComb)) ∧
    (¬(CompactSpace TopologyByExample.RayExtensionComb)) ∧ (¬(ParacompactSpace
    TopologyByExample.RayExtensionComb)) := ⟨fact528, fact572, fact573, fact574, fact532, fact526,
    fact533, fact536, fact535, fact541, fact544, fact543, fact547, fact522, fact523, fact575,
    fact530, fact576, fact529, fact548, fact577, fact578, fact559, fact579, fact580, fact581,
    fact582, fact539, fact567, fact569⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises238 : Core.studyRow (TopologyByExample.RayExtensionComb) = (fun i ↦ (269697 :
    Nat).testBit i.val) :=
  Core.mk_realises 269697 (dec_true fact528) (dec_false fact572) (dec_false fact573) (dec_false
    fact574) (dec_false fact532) (dec_false fact526) (dec_false fact533) (dec_true fact536)
    (dec_true fact535) (dec_false fact541) (dec_true fact544) (dec_true fact543) (dec_true fact547)
    (dec_false fact522) (dec_false fact523) (dec_false fact575) (dec_false fact530) (dec_false
    fact576) (dec_true fact529) (dec_false fact548) (dec_false fact577) (dec_false fact578)
    (dec_false fact559) (dec_false fact579) (dec_false fact580) (dec_false fact581) (dec_false
    fact582) (dec_false fact539) (dec_false fact567) (dec_false fact569)

/-- Existence of the indicated topological profile. -/
theorem existsRow238 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269697
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RayExtensionComb), inferInstance, realises238⟩
-- 000000011011110000100000000000: product(indiscrete-pair, ray-extension-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness263 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(CompletelyRegularSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (NormalSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.RayExtensionBernsteinCone))) ∧ (CompletelyNormalSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone))) ∧ (¬(PerfectlyNormalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (PreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone))) ∧
    (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone))) ∧ (TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))
    ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)))) := ⟨fact584, fact585, fact586, fact587,
    fact588, fact594, fact597, fact600, fact601, fact605, fact608, fact609, fact614, fact616,
    fact617, fact618, fact619, fact620, fact621, fact622, fact623, fact624, fact626, fact627,
    fact628, fact629, fact630, fact631, fact634, fact636⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises263 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionBernsteinCone)) = (fun i ↦ (277888 : Nat).testBit i.val) :=
  Core.mk_realises 277888 (dec_false fact584) (dec_false fact585) (dec_false fact586) (dec_false
    fact587) (dec_false fact588) (dec_false fact594) (dec_false fact597) (dec_true fact600)
    (dec_true fact601) (dec_false fact605) (dec_true fact608) (dec_true fact609) (dec_true fact614)
    (dec_true fact616) (dec_false fact617) (dec_false fact618) (dec_false fact619) (dec_false
    fact620) (dec_true fact621) (dec_false fact622) (dec_false fact623) (dec_false fact624)
    (dec_false fact626) (dec_false fact627) (dec_false fact628) (dec_false fact629) (dec_false
    fact630) (dec_false fact631) (dec_false fact634) (dec_false fact636)

/-- Existence of the indicated topological profile. -/
theorem existsRow263 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277888
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionBernsteinCone)), inferInstance,
    realises263⟩
-- 100000011011110000100000000000: ray-extension-bernstein-cone

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness264 : (T0Space TopologyByExample.RayExtensionBernsteinCone) ∧ (¬(T1Space
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(T2Space
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(T25Space
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(RegularSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (NormalSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧ (CompletelyNormalSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (PreconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧ (LocallyConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RayExtensionBernsteinCone)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RayExtensionBernsteinCone) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.RayExtensionBernsteinCone))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(DiscreteTopology TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.RayExtensionBernsteinCone)) ∧
    (¬(CompactSpace TopologyByExample.RayExtensionBernsteinCone)) ∧ (¬(ParacompactSpace
    TopologyByExample.RayExtensionBernsteinCone)) := ⟨fact637, fact639, fact640, fact641, fact642,
    fact593, fact596, fact599, fact598, fact604, fact607, fact606, fact610, fact615, fact590,
    fact643, fact611, fact644, fact595, fact613, fact647, fact648, fact625, fact645, fact646,
    fact649, fact650, fact602, fact633, fact635⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises264 : Core.studyRow (TopologyByExample.RayExtensionBernsteinCone) = (fun i ↦
    (277889 : Nat).testBit i.val) :=
  Core.mk_realises 277889 (dec_true fact637) (dec_false fact639) (dec_false fact640) (dec_false
    fact641) (dec_false fact642) (dec_false fact593) (dec_false fact596) (dec_true fact599)
    (dec_true fact598) (dec_false fact604) (dec_true fact607) (dec_true fact606) (dec_true fact610)
    (dec_true fact615) (dec_false fact590) (dec_false fact643) (dec_false fact611) (dec_false
    fact644) (dec_true fact595) (dec_false fact613) (dec_false fact647) (dec_false fact648)
    (dec_false fact625) (dec_false fact645) (dec_false fact646) (dec_false fact649) (dec_false
    fact650) (dec_false fact602) (dec_false fact633) (dec_false fact635)

/-- Existence of the indicated topological profile. -/
theorem existsRow264 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277889
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RayExtensionBernsteinCone), inferInstance, realises264⟩
-- 000000010011111100100000000000: product(indiscrete-pair, ray-extension-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness291 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(RegularSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(CompletelyRegularSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc))))
    ∧ (NormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc))) ∧
    (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧
    (PreconnectedSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc))) ∧
    (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc))) ∧ (TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc))) ∧
    (LocallyPathConnectedSpace ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))
    ∧ (TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)))) := ⟨fact651, fact652, fact653, fact654, fact655,
    fact656, fact657, fact658, fact659, fact660, fact663, fact664, fact669, fact670, fact671,
    fact673, fact675, fact676, fact677, fact678, fact679, fact680, fact682, fact683, fact684,
    fact685, fact686, fact687, fact690, fact691⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises291 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.RayExtensionRudinArc)) = (fun i ↦ (326784 : Nat).testBit i.val) :=
  Core.mk_realises 326784 (dec_false fact651) (dec_false fact652) (dec_false fact653) (dec_false
    fact654) (dec_false fact655) (dec_false fact656) (dec_false fact657) (dec_true fact658)
    (dec_false fact659) (dec_false fact660) (dec_true fact663) (dec_true fact664) (dec_true
    fact669) (dec_true fact670) (dec_true fact671) (dec_true fact673) (dec_false fact675)
    (dec_false fact676) (dec_true fact677) (dec_false fact678) (dec_false fact679) (dec_false
    fact680) (dec_false fact682) (dec_false fact683) (dec_false fact684) (dec_false fact685)
    (dec_false fact686) (dec_false fact687) (dec_false fact690) (dec_false fact691)

/-- Existence of the indicated topological profile. -/
theorem existsRow291 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326784
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.RayExtensionRudinArc)), inferInstance, realises291⟩
-- 100000010011111100100000000000: ray-extension-rudin-arc

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness292 : (T0Space TopologyByExample.RayExtensionRudinArc) ∧ (¬(T1Space
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(T2Space TopologyByExample.RayExtensionRudinArc))
    ∧ (¬(T25Space TopologyByExample.RayExtensionRudinArc)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RayExtensionRudinArc)) ∧
    (¬(RegularSpace TopologyByExample.RayExtensionRudinArc)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (NormalSpace TopologyByExample.RayExtensionRudinArc)
    ∧ (¬(CompletelyNormalSpace TopologyByExample.RayExtensionRudinArc)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (PreconnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (LocallyConnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (LocallyPathConnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RayExtensionRudinArc)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RayExtensionRudinArc) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(DiscreteTopology
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(CompactSpace
    TopologyByExample.RayExtensionRudinArc)) ∧ (¬(ParacompactSpace
    TopologyByExample.RayExtensionRudinArc)) := ⟨fact692, fact694, fact695, fact696, fact697,
    fact478, fact481, fact483, fact474, fact475, fact662, fact661, fact665, fact493, fact492,
    fact491, fact698, fact699, fact480, fact668, fact700, fact701, fact681, fact702, fact667,
    fact703, fact704, fact509, fact689, fact513⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises292 : Core.studyRow (TopologyByExample.RayExtensionRudinArc) = (fun i ↦ (326785 :
    Nat).testBit i.val) :=
  Core.mk_realises 326785 (dec_true fact692) (dec_false fact694) (dec_false fact695) (dec_false
    fact696) (dec_false fact697) (dec_false fact478) (dec_false fact481) (dec_true fact483)
    (dec_false fact474) (dec_false fact475) (dec_true fact662) (dec_true fact661) (dec_true
    fact665) (dec_true fact493) (dec_true fact492) (dec_true fact491) (dec_false fact698)
    (dec_false fact699) (dec_true fact480) (dec_false fact668) (dec_false fact700) (dec_false
    fact701) (dec_false fact681) (dec_false fact702) (dec_false fact667) (dec_false fact703)
    (dec_false fact704) (dec_false fact509) (dec_false fact689) (dec_false fact513)

/-- Existence of the indicated topological profile. -/
theorem existsRow292 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326785
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RayExtensionRudinArc), inferInstance, realises292⟩
-- 100000000011011011100000000000: closed-extension(rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness296 : (T0Space (TopologyByExample.ClosedExtension (ℚ))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (ℚ)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension (ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension (ℚ)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    (ℚ)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension (ℚ)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (ℚ)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (ℚ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (ℚ)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedExtension
    (ℚ)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedExtension (ℚ)))) := ⟨fact705, fact707,
    fact708, fact709, fact710, fact711, fact712, fact718, fact722, fact723, fact725, fact724,
    fact726, fact728, fact727, fact729, fact731, fact730, fact714, fact732, fact733, fact734,
    fact735, fact736, fact738, fact739, fact741, fact747, fact748, fact750⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises296 : Core.studyRow (TopologyByExample.ClosedExtension (ℚ)) = (fun i ↦ (486401 :
    Nat).testBit i.val) :=
  Core.mk_realises 486401 (dec_true fact705) (dec_false fact707) (dec_false fact708) (dec_false
    fact709) (dec_false fact710) (dec_false fact711) (dec_false fact712) (dec_false fact718)
    (dec_false fact722) (dec_false fact723) (dec_true fact725) (dec_true fact724) (dec_false
    fact726) (dec_true fact728) (dec_true fact727) (dec_false fact729) (dec_true fact731) (dec_true
    fact730) (dec_true fact714) (dec_false fact732) (dec_false fact733) (dec_false fact734)
    (dec_false fact735) (dec_false fact736) (dec_false fact738) (dec_false fact739) (dec_false
    fact741) (dec_false fact747) (dec_false fact748) (dec_false fact750)

/-- Existence of the indicated topological profile. -/
theorem existsRow296 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (486401
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (ℚ)), inferInstance, realises296⟩
-- 111110000000000000011000000000: sum(rational-extension-plane, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness371 : (T0Space ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.RationalExtensionPlane)
    ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (T2Space
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (T25Space ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(RegularSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompactSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)))) :=
    ⟨fact753, fact759, fact760, fact761, fact762, fact765, fact767, fact771, fact773, fact776,
    fact779, fact780, fact781, fact786, fact789, fact790, fact791, fact792, fact793, fact795,
    fact796, fact798, fact800, fact801, fact802, fact803, fact805, fact806, fact810, fact812⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises371 : Core.studyRow ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (1572895 : Nat).testBit i.val) :=
  Core.mk_realises 1572895 (dec_true fact753) (dec_true fact759) (dec_true fact760) (dec_true
    fact761) (dec_true fact762) (dec_false fact765) (dec_false fact767) (dec_false fact771)
    (dec_false fact773) (dec_false fact776) (dec_false fact779) (dec_false fact780) (dec_false
    fact781) (dec_false fact786) (dec_false fact789) (dec_false fact790) (dec_false fact791)
    (dec_false fact792) (dec_false fact793) (dec_true fact795) (dec_true fact796) (dec_false
    fact798) (dec_false fact800) (dec_false fact801) (dec_false fact802) (dec_false fact803)
    (dec_false fact805) (dec_false fact806) (dec_false fact810) (dec_false fact812)

/-- Existence of the indicated topological profile. -/
theorem existsRow371 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572895 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.RudinDowker.Space)),
    inferInstance, realises371⟩
-- 111111000000000000011000000000: product( mysior-space, sum( naturals-continuum-power,
--   punctured-knaster-kuratowski-fan))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness373 : (T0Space ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (T1Space ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (T2Space ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (T25Space ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (RegularSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(NormalSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(CompactSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))))) := ⟨fact817, fact819, fact823, fact828,
    fact830, fact833, fact837, fact838, fact839, fact840, fact841, fact842, fact843, fact844,
    fact845, fact846, fact850, fact851, fact852, fact855, fact857, fact860, fact861, fact863,
    fact864, fact865, fact866, fact868, fact869, fact870⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises373 : Core.studyRow ((TopologyByExample.Mysior) ×
    ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))) = (fun i ↦ (1572927 : Nat).testBit i.val)
    :=
  Core.mk_realises 1572927 (dec_true fact817) (dec_true fact819) (dec_true fact823) (dec_true
    fact828) (dec_true fact830) (dec_true fact833) (dec_false fact837) (dec_false fact838)
    (dec_false fact839) (dec_false fact840) (dec_false fact841) (dec_false fact842) (dec_false
    fact843) (dec_false fact844) (dec_false fact845) (dec_false fact846) (dec_false fact850)
    (dec_false fact851) (dec_false fact852) (dec_true fact855) (dec_true fact857) (dec_false
    fact860) (dec_false fact861) (dec_false fact863) (dec_false fact864) (dec_false fact865)
    (dec_false fact866) (dec_false fact868) (dec_false fact869) (dec_false fact870)

/-- Existence of the indicated topological profile. -/
theorem existsRow373 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572927 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) × ((TopologyByExample.NaturalsContinuumPower) ⊕
    (TopologyByExample.PuncturedKnasterKuratowskiFan))), inferInstance, realises373⟩
-- 111110000000000000011001000000: sum(rational-extension-plane, solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness413 : (T0Space ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T1Space ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T2Space ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T25Space ((TopologyByExample.RationalExtensionPlane)
    ⊕ (TopologyByExample.SolomonScattered))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (¬(RegularSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(NormalSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompactSpace
    ((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)))) := ⟨fact871, fact872, fact873, fact874, fact875,
    fact876, fact877, fact878, fact879, fact880, fact882, fact883, fact884, fact885, fact886,
    fact887, fact888, fact889, fact890, fact891, fact892, fact893, fact894, fact895, fact896,
    fact897, fact898, fact899, fact900, fact901⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises413 : Core.studyRow ((TopologyByExample.RationalExtensionPlane) ⊕
    (TopologyByExample.SolomonScattered)) = (fun i ↦ (9961503 : Nat).testBit i.val) :=
  Core.mk_realises 9961503 (dec_true fact871) (dec_true fact872) (dec_true fact873) (dec_true
    fact874) (dec_true fact875) (dec_false fact876) (dec_false fact877) (dec_false fact878)
    (dec_false fact879) (dec_false fact880) (dec_false fact882) (dec_false fact883) (dec_false
    fact884) (dec_false fact885) (dec_false fact886) (dec_false fact887) (dec_false fact888)
    (dec_false fact889) (dec_false fact890) (dec_true fact891) (dec_true fact892) (dec_false
    fact893) (dec_false fact894) (dec_true fact895) (dec_false fact896) (dec_false fact897)
    (dec_false fact898) (dec_false fact899) (dec_false fact900) (dec_false fact901)

/-- Existence of the indicated topological profile. -/
theorem existsRow413 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961503 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RationalExtensionPlane) ⊕ (TopologyByExample.SolomonScattered)),
    inferInstance, realises413⟩
-- 111111110010000000000000000100: wedge( long-line, pathless-cone(
--   rational-sequence-compactification))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness460 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) := ⟨fact907,
    fact912, fact916, fact919, fact923, fact926, fact928, fact932, fact938, fact939, fact941,
    fact957, fact959, fact960, fact962, fact964, fact972, fact973, fact974, fact975, fact976,
    fact977, fact978, fact979, fact980, fact981, fact982, fact988, fact989, fact990⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises460 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) = (fun i ↦ (134219007 : Nat).testBit i.val) :=
  Core.mk_realises 134219007 (dec_true fact907) (dec_true fact912) (dec_true fact916) (dec_true
    fact919) (dec_true fact923) (dec_true fact926) (dec_true fact928) (dec_true fact932) (dec_false
    fact938) (dec_false fact939) (dec_true fact941) (dec_false fact957) (dec_false fact959)
    (dec_false fact960) (dec_false fact962) (dec_false fact964) (dec_false fact972) (dec_false
    fact973) (dec_false fact974) (dec_false fact975) (dec_false fact976) (dec_false fact977)
    (dec_false fact978) (dec_false fact979) (dec_false fact980) (dec_false fact981) (dec_false
    fact982) (dec_true fact988) (dec_false fact989) (dec_false fact990)

/-- Existence of the indicated topological profile. -/
theorem existsRow460 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219007 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence))), inferInstance, realises460⟩
-- 100000010011011000000000000100: wedge(long-line, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness593 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)))) := ⟨fact991, fact992,
    fact993, fact994, fact995, fact996, fact997, fact998, fact999, fact1000, fact1001, fact1002,
    fact1003, fact1004, fact1005, fact1006, fact1007, fact1008, fact1009, fact1010, fact1011,
    fact1012, fact1013, fact1014, fact1015, fact1016, fact1017, fact1018, fact1019, fact1020⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises593 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (134245505 :
    Nat).testBit i.val) :=
  Core.mk_realises 134245505 (dec_true fact991) (dec_false fact992) (dec_false fact993) (dec_false
    fact994) (dec_false fact995) (dec_false fact996) (dec_false fact997) (dec_true fact998)
    (dec_false fact999) (dec_false fact1000) (dec_true fact1001) (dec_true fact1002) (dec_false
    fact1003) (dec_true fact1004) (dec_true fact1005) (dec_false fact1006) (dec_false fact1007)
    (dec_false fact1008) (dec_false fact1009) (dec_false fact1010) (dec_false fact1011) (dec_false
    fact1012) (dec_false fact1013) (dec_false fact1014) (dec_false fact1015) (dec_false fact1016)
    (dec_false fact1017) (dec_true fact1018) (dec_false fact1019) (dec_false fact1020)

/-- Existence of the indicated topological profile. -/
theorem existsRow593 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245505 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.PosetTwoZeros)), inferInstance, realises593⟩
-- 111110000000000000011000000100: sum(rationals, rational-extension-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness823 : (T0Space ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane))) ∧ (T1Space ((ℚ)
    ⊕ (TopologyByExample.RationalExtensionPlane))) ∧ (T2Space ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane))) ∧ (T25Space ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane))) ∧ (¬(RegularSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(CompletelyRegularSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(NormalSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(CompletelyNormalSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(PerfectlyNormalSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ)
    ⊕ (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane))) ∧ (TotallyDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane))) ∧ (¬(TotallySeparatedSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(ZeroDimensionalSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(DiscreteTopology ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane))) ∧ (¬(CompactSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) ∧ (¬(ParacompactSpace ((ℚ) ⊕
    (TopologyByExample.RationalExtensionPlane)))) := ⟨fact1021, fact1022, fact1023, fact1024,
    fact1025, fact1026, fact1027, fact1028, fact1029, fact1030, fact1031, fact1032, fact1033,
    fact1034, fact1035, fact1036, fact1037, fact1038, fact1039, fact1040, fact1041, fact1042,
    fact1043, fact1044, fact1045, fact1046, fact1047, fact1049, fact1050, fact1051⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises823 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)) = (fun i ↦
    (135790623 : Nat).testBit i.val) :=
  Core.mk_realises 135790623 (dec_true fact1021) (dec_true fact1022) (dec_true fact1023) (dec_true
    fact1024) (dec_true fact1025) (dec_false fact1026) (dec_false fact1027) (dec_false fact1028)
    (dec_false fact1029) (dec_false fact1030) (dec_false fact1031) (dec_false fact1032) (dec_false
    fact1033) (dec_false fact1034) (dec_false fact1035) (dec_false fact1036) (dec_false fact1037)
    (dec_false fact1038) (dec_false fact1039) (dec_true fact1040) (dec_true fact1041) (dec_false
    fact1042) (dec_false fact1043) (dec_false fact1044) (dec_false fact1045) (dec_false fact1046)
    (dec_false fact1047) (dec_true fact1049) (dec_false fact1050) (dec_false fact1051)

/-- Existence of the indicated topological profile. -/
theorem existsRow823 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790623 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.RationalExtensionPlane)), inferInstance, realises823⟩
-- 100000000011000000100001000100: product(omega-one-tail-omega-one, pseudocircle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness855 : (T0Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(NormalSpace ((TopologyByExample.OmegaOneTailOmegaOne)
    × (TopologyByExample.Pseudocircle)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (PreconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(CompactSpace ((TopologyByExample.OmegaOneTailOmegaOne)
    × (TopologyByExample.Pseudocircle)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)))) := ⟨fact1053,
    fact1056, fact1057, fact1058, fact1059, fact1060, fact1061, fact1063, fact1065, fact1066,
    fact1068, fact1072, fact1078, fact1079, fact1080, fact1081, fact1084, fact1085, fact1088,
    fact1089, fact1090, fact1091, fact1092, fact1075, fact1076, fact1093, fact1094, fact1096,
    fact1097, fact1098⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises855 : Core.studyRow ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.Pseudocircle)) = (fun i ↦ (142871553 : Nat).testBit i.val) :=
  Core.mk_realises 142871553 (dec_true fact1053) (dec_false fact1056) (dec_false fact1057)
    (dec_false fact1058) (dec_false fact1059) (dec_false fact1060) (dec_false fact1061) (dec_false
    fact1063) (dec_false fact1065) (dec_false fact1066) (dec_true fact1068) (dec_true fact1072)
    (dec_false fact1078) (dec_false fact1079) (dec_false fact1080) (dec_false fact1081) (dec_false
    fact1084) (dec_false fact1085) (dec_true fact1088) (dec_false fact1089) (dec_false fact1090)
    (dec_false fact1091) (dec_false fact1092) (dec_true fact1075) (dec_false fact1076) (dec_false
    fact1093) (dec_false fact1094) (dec_true fact1096) (dec_false fact1097) (dec_false fact1098)

/-- Existence of the indicated topological profile. -/
theorem existsRow855 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142871553 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.Pseudocircle)), inferInstance,
    realises855⟩
-- 100000000011010000100001000100: product(omega-one-tail-khalimsky-omega-one, pseudocircle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness859 : (T0Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(T2Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(NormalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (PreconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne)
    × (TopologyByExample.Pseudocircle))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)))) := ⟨fact1099, fact1101, fact1102, fact1103, fact1104,
    fact1105, fact1106, fact1107, fact1108, fact1109, fact1110, fact1111, fact1115, fact1117,
    fact1118, fact1119, fact1120, fact1121, fact1122, fact1123, fact1124, fact1125, fact1126,
    fact1112, fact1113, fact1127, fact1128, fact1129, fact1130, fact1131⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises859 : Core.studyRow ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ×
    (TopologyByExample.Pseudocircle)) = (fun i ↦ (142879745 : Nat).testBit i.val) :=
  Core.mk_realises 142879745 (dec_true fact1099) (dec_false fact1101) (dec_false fact1102)
    (dec_false fact1103) (dec_false fact1104) (dec_false fact1105) (dec_false fact1106) (dec_false
    fact1107) (dec_false fact1108) (dec_false fact1109) (dec_true fact1110) (dec_true fact1111)
    (dec_false fact1115) (dec_true fact1117) (dec_false fact1118) (dec_false fact1119) (dec_false
    fact1120) (dec_false fact1121) (dec_true fact1122) (dec_false fact1123) (dec_false fact1124)
    (dec_false fact1125) (dec_false fact1126) (dec_true fact1112) (dec_false fact1113) (dec_false
    fact1127) (dec_false fact1128) (dec_true fact1129) (dec_false fact1130) (dec_false fact1131)

/-- Existence of the indicated topological profile. -/
theorem existsRow859 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142879745 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) × (TopologyByExample.Pseudocircle)),
    inferInstance, realises859⟩
-- 111110000000000000011001000100: rational-extension-plane

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness869 : (T0Space TopologyByExample.RationalExtensionPlane) ∧ (T1Space
    TopologyByExample.RationalExtensionPlane) ∧ (T2Space TopologyByExample.RationalExtensionPlane)
    ∧ (T25Space TopologyByExample.RationalExtensionPlane) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RationalExtensionPlane) ∧
    (¬(RegularSpace TopologyByExample.RationalExtensionPlane)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(NormalSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(PreconnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RationalExtensionPlane) ∧ (TotallyDisconnectedSpace
    TopologyByExample.RationalExtensionPlane) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.RationalExtensionPlane) ∧ (¬(DiscreteTopology
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RationalExtensionPlane) ∧ (¬(CompactSpace
    TopologyByExample.RationalExtensionPlane)) ∧ (¬(ParacompactSpace
    TopologyByExample.RationalExtensionPlane)) := ⟨fact752, fact758, fact757, fact756, fact755,
    fact764, fact766, fact770, fact772, fact775, fact1136, fact1137, fact1138, fact785, fact788,
    fact787, fact1133, fact1139, fact1132, fact794, fact782, fact797, fact799, fact751, fact784,
    fact783, fact804, fact1048, fact809, fact811⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises869 : Core.studyRow (TopologyByExample.RationalExtensionPlane) = (fun i ↦
    (144179231 : Nat).testBit i.val) :=
  Core.mk_realises 144179231 (dec_true fact752) (dec_true fact758) (dec_true fact757) (dec_true
    fact756) (dec_true fact755) (dec_false fact764) (dec_false fact766) (dec_false fact770)
    (dec_false fact772) (dec_false fact775) (dec_false fact1136) (dec_false fact1137) (dec_false
    fact1138) (dec_false fact785) (dec_false fact788) (dec_false fact787) (dec_false fact1133)
    (dec_false fact1139) (dec_false fact1132) (dec_true fact794) (dec_true fact782) (dec_false
    fact797) (dec_false fact799) (dec_true fact751) (dec_false fact784) (dec_false fact783)
    (dec_false fact804) (dec_true fact1048) (dec_false fact809) (dec_false fact811)

/-- Existence of the indicated topological profile. -/
theorem existsRow869 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179231 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RationalExtensionPlane), inferInstance, realises869⟩
-- 111111110000000000011111000100: sum(omega-one, rational-sequence-compactification)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness879 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T2Space ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T25Space ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧ (RegularSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (NormalSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOne)
    ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne)
    ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.OmegaOne)
    ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (ZeroDimensionalSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (OnePoint TopologyByExample.RationalSequence)))) := ⟨fact1140, fact1141, fact1142, fact1143,
    fact1144, fact1145, fact1146, fact1148, fact1149, fact1150, fact1153, fact1156, fact1157,
    fact1158, fact1159, fact1160, fact1161, fact1162, fact1155, fact1163, fact1151, fact1166,
    fact1167, fact1154, fact1152, fact1168, fact1169, fact1170, fact1171, fact1172⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises879 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕ (OnePoint
    TopologyByExample.RationalSequence)) = (fun i ↦ (150470911 : Nat).testBit i.val) :=
  Core.mk_realises 150470911 (dec_true fact1140) (dec_true fact1141) (dec_true fact1142) (dec_true
    fact1143) (dec_true fact1144) (dec_true fact1145) (dec_true fact1146) (dec_true fact1148)
    (dec_false fact1149) (dec_false fact1150) (dec_false fact1153) (dec_false fact1156) (dec_false
    fact1157) (dec_false fact1158) (dec_false fact1159) (dec_false fact1160) (dec_false fact1161)
    (dec_false fact1162) (dec_false fact1155) (dec_true fact1163) (dec_true fact1151) (dec_true
    fact1166) (dec_true fact1167) (dec_true fact1154) (dec_false fact1152) (dec_false fact1168)
    (dec_false fact1169) (dec_true fact1170) (dec_false fact1171) (dec_false fact1172)

/-- Existence of the indicated topological profile. -/
theorem existsRow879 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (150470911 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (OnePoint TopologyByExample.RationalSequence)), inferInstance,
    realises879⟩
-- 100000000000000000000000000101: sum(khalimsky-line, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness883 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕ (ℚ))) ∧ (¬(T1Space
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕
    (ℚ)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧
    (¬(RegularSpace ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (ℚ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (ℚ)))) ∧ (ParacompactSpace ((TopologyByExample.KhalimskyLine) ⊕ (ℚ))) := ⟨fact1173, fact1174,
    fact1175, fact1176, fact1177, fact1178, fact1179, fact1180, fact1181, fact1182, fact1183,
    fact1184, fact1185, fact1186, fact1187, fact1188, fact1189, fact1190, fact1191, fact1192,
    fact1193, fact1194, fact1195, fact1196, fact1197, fact1198, fact1199, fact1200, fact1201,
    fact1202⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises883 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕ (ℚ)) = (fun i ↦
    (671088641 : Nat).testBit i.val) :=
  Core.mk_realises 671088641 (dec_true fact1173) (dec_false fact1174) (dec_false fact1175)
    (dec_false fact1176) (dec_false fact1177) (dec_false fact1178) (dec_false fact1179) (dec_false
    fact1180) (dec_false fact1181) (dec_false fact1182) (dec_false fact1183) (dec_false fact1184)
    (dec_false fact1185) (dec_false fact1186) (dec_false fact1187) (dec_false fact1188) (dec_false
    fact1189) (dec_false fact1190) (dec_false fact1191) (dec_false fact1192) (dec_false fact1193)
    (dec_false fact1194) (dec_false fact1195) (dec_false fact1196) (dec_false fact1197) (dec_false
    fact1198) (dec_false fact1199) (dec_true fact1200) (dec_false fact1201) (dec_true fact1202)

/-- Existence of the indicated topological profile. -/
theorem existsRow883 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088641 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (ℚ)), inferInstance, realises883⟩
-- 100000010000000000000000000101: sum(integer-broom, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness886 : (T0Space ((TopologyByExample.IntegerBroom) ⊕ (ℚ))) ∧ (¬(T1Space
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ⊕
    (ℚ)))) ∧ (¬(T25Space ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧
    (¬(RegularSpace ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) ⊕
    (ℚ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IntegerBroom) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (ℚ)))) ∧ (ParacompactSpace ((TopologyByExample.IntegerBroom) ⊕ (ℚ))) := ⟨fact1203, fact1204,
    fact1205, fact1206, fact1207, fact1208, fact1209, fact1210, fact1211, fact1212, fact1213,
    fact1214, fact1215, fact1216, fact1217, fact1218, fact1219, fact1220, fact1221, fact1222,
    fact1223, fact1224, fact1225, fact1226, fact1227, fact1228, fact1229, fact1230, fact1231,
    fact1232⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises886 : Core.studyRow ((TopologyByExample.IntegerBroom) ⊕ (ℚ)) = (fun i ↦ (671088769
    : Nat).testBit i.val) :=
  Core.mk_realises 671088769 (dec_true fact1203) (dec_false fact1204) (dec_false fact1205)
    (dec_false fact1206) (dec_false fact1207) (dec_false fact1208) (dec_false fact1209) (dec_true
    fact1210) (dec_false fact1211) (dec_false fact1212) (dec_false fact1213) (dec_false fact1214)
    (dec_false fact1215) (dec_false fact1216) (dec_false fact1217) (dec_false fact1218) (dec_false
    fact1219) (dec_false fact1220) (dec_false fact1221) (dec_false fact1222) (dec_false fact1223)
    (dec_false fact1224) (dec_false fact1225) (dec_false fact1226) (dec_false fact1227) (dec_false
    fact1228) (dec_false fact1229) (dec_true fact1230) (dec_false fact1231) (dec_true fact1232)

/-- Existence of the indicated topological profile. -/
theorem existsRow886 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088769 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) ⊕ (ℚ)), inferInstance, realises886⟩
-- 111111110000000000000000000101: sum(continuum-cube, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness888 : (T0Space ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.ContinuumCube) ⊕
    (ℚ))) ∧ (T25Space ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧
    (RegularSpace ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (ℚ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.ContinuumCube)
    ⊕ (ℚ)))) ∧ (ParacompactSpace ((TopologyByExample.ContinuumCube) ⊕ (ℚ))) := ⟨fact1233, fact1234,
    fact1235, fact1236, fact1237, fact1238, fact1239, fact1240, fact1241, fact1242, fact1244,
    fact1245, fact1246, fact1247, fact1248, fact1249, fact1250, fact1252, fact1253, fact1251,
    fact1254, fact1255, fact1256, fact1257, fact1258, fact1259, fact1260, fact1261, fact1262,
    fact1263⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises888 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕ (ℚ)) = (fun i ↦
    (671088895 : Nat).testBit i.val) :=
  Core.mk_realises 671088895 (dec_true fact1233) (dec_true fact1234) (dec_true fact1235) (dec_true
    fact1236) (dec_true fact1237) (dec_true fact1238) (dec_true fact1239) (dec_true fact1240)
    (dec_false fact1241) (dec_false fact1242) (dec_false fact1244) (dec_false fact1245) (dec_false
    fact1246) (dec_false fact1247) (dec_false fact1248) (dec_false fact1249) (dec_false fact1250)
    (dec_false fact1252) (dec_false fact1253) (dec_false fact1251) (dec_false fact1254) (dec_false
    fact1255) (dec_false fact1256) (dec_false fact1257) (dec_false fact1258) (dec_false fact1259)
    (dec_false fact1260) (dec_true fact1261) (dec_false fact1262) (dec_true fact1263)

/-- Existence of the indicated topological profile. -/
theorem existsRow888 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088895 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ContinuumCube) ⊕ (ℚ)), inferInstance, realises888⟩
-- 000000011000000000000000000101: sum(rationals, open-extension(indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness889 : (¬(T0Space ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))))
    ∧ (¬(T1Space ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T2Space
    ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T25Space ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(RegularSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (NormalSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (CompletelyNormalSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(LocallyPathConnectedSpace ((ℚ)
    ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℚ) ⊕
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (ParacompactSpace ((ℚ) ⊕ (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) := ⟨fact1264, fact1265, fact1266, fact1267, fact1268, fact1269,
    fact1270, fact1271, fact1272, fact1273, fact1277, fact1278, fact1281, fact1282, fact1283,
    fact1284, fact1288, fact1289, fact1276, fact1290, fact1291, fact1292, fact1293, fact1295,
    fact1279, fact1296, fact1297, fact1298, fact1299, fact1300⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises889 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))) = (fun i ↦ (671089024 : Nat).testBit i.val) :=
  Core.mk_realises 671089024 (dec_false fact1264) (dec_false fact1265) (dec_false fact1266)
    (dec_false fact1267) (dec_false fact1268) (dec_false fact1269) (dec_false fact1270) (dec_true
    fact1271) (dec_true fact1272) (dec_false fact1273) (dec_false fact1277) (dec_false fact1278)
    (dec_false fact1281) (dec_false fact1282) (dec_false fact1283) (dec_false fact1284) (dec_false
    fact1288) (dec_false fact1289) (dec_false fact1276) (dec_false fact1290) (dec_false fact1291)
    (dec_false fact1292) (dec_false fact1293) (dec_false fact1295) (dec_false fact1279) (dec_false
    fact1296) (dec_false fact1297) (dec_true fact1298) (dec_false fact1299) (dec_true fact1300)

/-- Existence of the indicated topological profile. -/
theorem existsRow889 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089024 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.OpenExtension (WithTopology Bool ⊤))), inferInstance, realises889⟩
-- 100000011000000000000000000101: sum(rationals, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness890 : (T0Space ((ℚ) ⊕ (Prop))) ∧ (¬(T1Space ((ℚ) ⊕ (Prop)))) ∧ (¬(T2Space ((ℚ) ⊕
    (Prop)))) ∧ (¬(T25Space ((ℚ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℚ)
    ⊕ (Prop)))) ∧ (¬(RegularSpace ((ℚ) ⊕ (Prop)))) ∧ (¬(CompletelyRegularSpace ((ℚ) ⊕ (Prop)))) ∧
    (NormalSpace ((ℚ) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((ℚ) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace
    ((ℚ) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕ (Prop)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (Prop)))) ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((ℚ) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(ZeroDimensionalSpace ((ℚ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕ (Prop))))
    ∧ (¬(DiscreteTopology ((ℚ) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℚ) ⊕ (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕ (Prop))) ∧ (¬(CompactSpace ((ℚ) ⊕ (Prop))))
    ∧ (ParacompactSpace ((ℚ) ⊕ (Prop))) := ⟨fact1301, fact1302, fact1303, fact1304, fact1305,
    fact1306, fact1307, fact1308, fact1309, fact1310, fact1312, fact1313, fact1314, fact1315,
    fact1316, fact1317, fact1318, fact1319, fact1320, fact1321, fact1322, fact1323, fact1324,
    fact1325, fact1326, fact1327, fact1328, fact1329, fact1330, fact1331⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises890 : Core.studyRow ((ℚ) ⊕ (Prop)) = (fun i ↦ (671089025 : Nat).testBit i.val) :=
  Core.mk_realises 671089025 (dec_true fact1301) (dec_false fact1302) (dec_false fact1303)
    (dec_false fact1304) (dec_false fact1305) (dec_false fact1306) (dec_false fact1307) (dec_true
    fact1308) (dec_true fact1309) (dec_false fact1310) (dec_false fact1312) (dec_false fact1313)
    (dec_false fact1314) (dec_false fact1315) (dec_false fact1316) (dec_false fact1317) (dec_false
    fact1318) (dec_false fact1319) (dec_false fact1320) (dec_false fact1321) (dec_false fact1322)
    (dec_false fact1323) (dec_false fact1324) (dec_false fact1325) (dec_false fact1326) (dec_false
    fact1327) (dec_false fact1328) (dec_true fact1329) (dec_false fact1330) (dec_true fact1331)

/-- Existence of the indicated topological profile. -/
theorem existsRow890 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089025 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (Prop)), inferInstance, realises890⟩
-- 111111111000000000000000000101: sum(long-circle, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness892 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧ (T1Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧ (T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (ℚ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (ℚ))) ∧ (RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧ (CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (ℚ)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (ℚ))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)))) ∧
    (ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ))) := ⟨fact1332, fact1333,
    fact1334, fact1335, fact1336, fact1337, fact1338, fact1339, fact1340, fact1341, fact1342,
    fact1343, fact1344, fact1345, fact1346, fact1347, fact1348, fact1350, fact1351, fact1349,
    fact1352, fact1353, fact1354, fact1355, fact1356, fact1357, fact1358, fact1359, fact1360,
    fact1361⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises892 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)) = (fun i ↦
    (671089151 : Nat).testBit i.val) :=
  Core.mk_realises 671089151 (dec_true fact1332) (dec_true fact1333) (dec_true fact1334) (dec_true
    fact1335) (dec_true fact1336) (dec_true fact1337) (dec_true fact1338) (dec_true fact1339)
    (dec_true fact1340) (dec_false fact1341) (dec_false fact1342) (dec_false fact1343) (dec_false
    fact1344) (dec_false fact1345) (dec_false fact1346) (dec_false fact1347) (dec_false fact1348)
    (dec_false fact1350) (dec_false fact1351) (dec_false fact1349) (dec_false fact1352) (dec_false
    fact1353) (dec_false fact1354) (dec_false fact1355) (dec_false fact1356) (dec_false fact1357)
    (dec_false fact1358) (dec_true fact1359) (dec_false fact1360) (dec_true fact1361)

/-- Existence of the indicated topological profile. -/
theorem existsRow892 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089151 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (ℚ)), inferInstance, realises892⟩
-- 000001111100000000000000000101: indiscrete-loop-blowup(rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness893 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ))))
    ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (ℚ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℚ)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℚ))) := ⟨fact1362, fact1363, fact1364, fact1365,
    fact1366, fact1367, fact1368, fact1369, fact1370, fact1371, fact1373, fact1376, fact1377,
    fact1378, fact1379, fact1380, fact1381, fact1382, fact1383, fact1384, fact1385, fact1386,
    fact1387, fact1388, fact1390, fact1391, fact1392, fact1393, fact1394, fact1395⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises893 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (ℚ)) = (fun i ↦
    (671089632 : Nat).testBit i.val) :=
  Core.mk_realises 671089632 (dec_false fact1362) (dec_false fact1363) (dec_false fact1364)
    (dec_false fact1365) (dec_false fact1366) (dec_true fact1367) (dec_true fact1368) (dec_true
    fact1369) (dec_true fact1370) (dec_true fact1371) (dec_false fact1373) (dec_false fact1376)
    (dec_false fact1377) (dec_false fact1378) (dec_false fact1379) (dec_false fact1380) (dec_false
    fact1381) (dec_false fact1382) (dec_false fact1383) (dec_false fact1384) (dec_false fact1385)
    (dec_false fact1386) (dec_false fact1387) (dec_false fact1388) (dec_false fact1390) (dec_false
    fact1391) (dec_false fact1392) (dec_true fact1393) (dec_false fact1394) (dec_true fact1395)

/-- Existence of the indicated topological profile. -/
theorem existsRow893 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089632 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (ℚ)), inferInstance, realises893⟩
-- 100000010000010000000000000101: sum(bernstein-connected-set, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness935 : (T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(RegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (NormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))) ∧
    (¬(CompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))) := ⟨fact1396,
    fact1397, fact1398, fact1399, fact1400, fact1401, fact1402, fact1403, fact1404, fact1405,
    fact1408, fact1409, fact1410, fact1411, fact1412, fact1413, fact1414, fact1415, fact1416,
    fact1417, fact1418, fact1419, fact1420, fact1421, fact1422, fact1423, fact1424, fact1425,
    fact1426, fact1427⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises935 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (671096961 : Nat).testBit i.val) :=
  Core.mk_realises 671096961 (dec_true fact1396) (dec_false fact1397) (dec_false fact1398)
    (dec_false fact1399) (dec_false fact1400) (dec_false fact1401) (dec_false fact1402) (dec_true
    fact1403) (dec_false fact1404) (dec_false fact1405) (dec_false fact1408) (dec_false fact1409)
    (dec_false fact1410) (dec_true fact1411) (dec_false fact1412) (dec_false fact1413) (dec_false
    fact1414) (dec_false fact1415) (dec_false fact1416) (dec_false fact1417) (dec_false fact1418)
    (dec_false fact1419) (dec_false fact1420) (dec_false fact1421) (dec_false fact1422) (dec_false
    fact1423) (dec_false fact1424) (dec_true fact1425) (dec_false fact1426) (dec_true fact1427)

/-- Existence of the indicated topological profile. -/
theorem existsRow935 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096961 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises935⟩
-- 000000010010010000000000000101: indiscrete-loop-blowup( wedge( bernstein-connected-set,
--   poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness947 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) := ⟨fact1429,
    fact1430, fact1431, fact1432, fact1433, fact1435, fact1437, fact1439, fact1441, fact1443,
    fact1445, fact1447, fact1449, fact1451, fact1453, fact1454, fact1455, fact1456, fact1457,
    fact1458, fact1459, fact1460, fact1461, fact1462, fact1465, fact1466, fact1467, fact1469,
    fact1471, fact1473⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises947 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))) = (fun i ↦ (671097984 : Nat).testBit i.val) :=
  Core.mk_realises 671097984 (dec_false fact1429) (dec_false fact1430) (dec_false fact1431)
    (dec_false fact1432) (dec_false fact1433) (dec_false fact1435) (dec_false fact1437) (dec_true
    fact1439) (dec_false fact1441) (dec_false fact1443) (dec_true fact1445) (dec_false fact1447)
    (dec_false fact1449) (dec_true fact1451) (dec_false fact1453) (dec_false fact1454) (dec_false
    fact1455) (dec_false fact1456) (dec_false fact1457) (dec_false fact1458) (dec_false fact1459)
    (dec_false fact1460) (dec_false fact1461) (dec_false fact1462) (dec_false fact1465) (dec_false
    fact1466) (dec_false fact1467) (dec_true fact1469) (dec_false fact1471) (dec_true fact1473)

/-- Existence of the indicated topological profile. -/
theorem existsRow947 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097984 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))), inferInstance,
    realises947⟩
-- 100000010010010000000000000101: wedge(bernstein-connected-set, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness948 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros))) := ⟨fact1474,
    fact1475, fact1476, fact1477, fact1478, fact1434, fact1436, fact1438, fact1440, fact1442,
    fact1444, fact1446, fact1448, fact1450, fact1452, fact1479, fact1481, fact1482, fact1480,
    fact1483, fact1484, fact1485, fact1486, fact1487, fact1488, fact1489, fact1490, fact1468,
    fact1470, fact1472⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises948 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.PosetTwoZeros)) = (fun i ↦
    (671097985 : Nat).testBit i.val) :=
  Core.mk_realises 671097985 (dec_true fact1474) (dec_false fact1475) (dec_false fact1476)
    (dec_false fact1477) (dec_false fact1478) (dec_false fact1434) (dec_false fact1436) (dec_true
    fact1438) (dec_false fact1440) (dec_false fact1442) (dec_true fact1444) (dec_false fact1446)
    (dec_false fact1448) (dec_true fact1450) (dec_false fact1452) (dec_false fact1479) (dec_false
    fact1481) (dec_false fact1482) (dec_false fact1480) (dec_false fact1483) (dec_false fact1484)
    (dec_false fact1485) (dec_false fact1486) (dec_false fact1487) (dec_false fact1488) (dec_false
    fact1489) (dec_false fact1490) (dec_true fact1468) (dec_false fact1470) (dec_true fact1472)

/-- Existence of the indicated topological profile. -/
theorem existsRow948 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097985 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.PosetTwoZeros)), inferInstance, realises948⟩
-- 100000010011010000000000000101: wedge(real-line, open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness961 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) := ⟨fact1491, fact1492,
    fact1493, fact1494, fact1495, fact1496, fact1497, fact1498, fact1499, fact1500, fact1501,
    fact1502, fact1503, fact1504, fact1505, fact1506, fact1508, fact1509, fact1507, fact1510,
    fact1511, fact1512, fact1513, fact1514, fact1515, fact1516, fact1517, fact1518, fact1519,
    fact1520⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises961 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) = (fun i ↦ (671100033 :
    Nat).testBit i.val) :=
  Core.mk_realises 671100033 (dec_true fact1491) (dec_false fact1492) (dec_false fact1493)
    (dec_false fact1494) (dec_false fact1495) (dec_false fact1496) (dec_false fact1497) (dec_true
    fact1498) (dec_false fact1499) (dec_false fact1500) (dec_true fact1501) (dec_true fact1502)
    (dec_false fact1503) (dec_true fact1504) (dec_false fact1505) (dec_false fact1506) (dec_false
    fact1508) (dec_false fact1509) (dec_false fact1507) (dec_false fact1510) (dec_false fact1511)
    (dec_false fact1512) (dec_false fact1513) (dec_false fact1514) (dec_false fact1515) (dec_false
    fact1516) (dec_false fact1517) (dec_true fact1518) (dec_false fact1519) (dec_true fact1520)

/-- Existence of the indicated topological profile. -/
theorem existsRow961 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100033 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))), inferInstance, realises961⟩
-- 100000010011110000000000000101: uniform-cone(sum(bernstein-connected-set, poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness971 : (T0Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T1Space
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(T25Space (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (NormalSpace (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(DiscreteTopology (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros)))) := ⟨fact1521, fact1522, fact1523, fact1524, fact1525,
    fact1526, fact1527, fact1529, fact1530, fact1531, fact1533, fact1532, fact1534, fact1535,
    fact1536, fact1537, fact1539, fact1540, fact1541, fact1542, fact1543, fact1544, fact1545,
    fact1546, fact1548, fact1547, fact1549, fact1550, fact1551, fact1552⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises971 : Core.studyRow (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.PosetTwoZeros))) = (fun i ↦
    (671104129 : Nat).testBit i.val) :=
  Core.mk_realises 671104129 (dec_true fact1521) (dec_false fact1522) (dec_false fact1523)
    (dec_false fact1524) (dec_false fact1525) (dec_false fact1526) (dec_false fact1527) (dec_true
    fact1529) (dec_false fact1530) (dec_false fact1531) (dec_true fact1533) (dec_true fact1532)
    (dec_true fact1534) (dec_true fact1535) (dec_false fact1536) (dec_false fact1537) (dec_false
    fact1539) (dec_false fact1540) (dec_false fact1541) (dec_false fact1542) (dec_false fact1543)
    (dec_false fact1544) (dec_false fact1545) (dec_false fact1546) (dec_false fact1548) (dec_false
    fact1547) (dec_false fact1549) (dec_true fact1550) (dec_false fact1551) (dec_true fact1552)

/-- Existence of the indicated topological profile. -/
theorem existsRow971 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104129 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.PosetTwoZeros))), inferInstance, realises971⟩
-- 000001110011110000000000000101: indiscrete-loop-blowup(product(long-circle, real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness972 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) ×
    (ℝ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay)
    × (ℝ)))) ∧ (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ)))) := ⟨fact1553, fact1554, fact1555, fact1556, fact1557,
    fact1558, fact1559, fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566,
    fact1567, fact1568, fact1569, fact1570, fact1571, fact1572, fact1573, fact1574, fact1575,
    fact1576, fact1577, fact1578, fact1579, fact1580, fact1581, fact1582⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises972 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.OpenLongRay) × (ℝ))) = (fun i ↦ (671104224 : Nat).testBit i.val) :=
  Core.mk_realises 671104224 (dec_false fact1553) (dec_false fact1554) (dec_false fact1555)
    (dec_false fact1556) (dec_false fact1557) (dec_true fact1558) (dec_true fact1559) (dec_true
    fact1560) (dec_false fact1561) (dec_false fact1562) (dec_true fact1563) (dec_true fact1564)
    (dec_true fact1565) (dec_true fact1566) (dec_false fact1567) (dec_false fact1568) (dec_false
    fact1569) (dec_false fact1570) (dec_false fact1571) (dec_false fact1572) (dec_false fact1573)
    (dec_false fact1574) (dec_false fact1575) (dec_false fact1576) (dec_false fact1577) (dec_false
    fact1578) (dec_false fact1579) (dec_true fact1580) (dec_false fact1581) (dec_true fact1582)

/-- Existence of the indicated topological profile. -/
theorem existsRow972 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104224 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.OpenLongRay) × (ℝ))),
    inferInstance, realises972⟩
-- 000000010000011000000000000101: sum(double-pointed-reals, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness983 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros))))
    ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompactSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros))) := ⟨fact1583, fact1584, fact1585, fact1586, fact1587,
    fact1588, fact1589, fact1590, fact1591, fact1592, fact1593, fact1594, fact1595, fact1596,
    fact1597, fact1598, fact1599, fact1601, fact1602, fact1603, fact1604, fact1605, fact1606,
    fact1607, fact1608, fact1609, fact1610, fact1611, fact1612, fact1613⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises983 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (671113344 : Nat).testBit i.val) :=
  Core.mk_realises 671113344 (dec_false fact1583) (dec_false fact1584) (dec_false fact1585)
    (dec_false fact1586) (dec_false fact1587) (dec_false fact1588) (dec_false fact1589) (dec_true
    fact1590) (dec_false fact1591) (dec_false fact1592) (dec_false fact1593) (dec_false fact1594)
    (dec_false fact1595) (dec_true fact1596) (dec_true fact1597) (dec_false fact1598) (dec_false
    fact1599) (dec_false fact1601) (dec_false fact1602) (dec_false fact1603) (dec_false fact1604)
    (dec_false fact1605) (dec_false fact1606) (dec_false fact1607) (dec_false fact1608) (dec_false
    fact1609) (dec_false fact1610) (dec_true fact1611) (dec_false fact1612) (dec_true fact1613)

/-- Existence of the indicated topological profile. -/
theorem existsRow983 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113344 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance, realises983⟩
-- 100000010000011000000000000101: sum(poset-two-zeros, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness984 : (T0Space ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ))) ∧ (¬(T1Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(T2Space ((TopologyByExample.PosetTwoZeros) ⊕
    (ℝ)))) ∧ (¬(T25Space ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧
    (¬(RegularSpace ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (NormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (ℝ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ))) ∧ (¬(CompactSpace ((TopologyByExample.PosetTwoZeros)
    ⊕ (ℝ)))) ∧ (ParacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ))) := ⟨fact1614, fact1615,
    fact1616, fact1617, fact1618, fact1619, fact1620, fact1621, fact1622, fact1623, fact1624,
    fact1625, fact1626, fact1627, fact1628, fact1629, fact1630, fact1631, fact1632, fact1633,
    fact1634, fact1635, fact1636, fact1637, fact1638, fact1639, fact1640, fact1641, fact1642,
    fact1643⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises984 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)) = (fun i ↦
    (671113345 : Nat).testBit i.val) :=
  Core.mk_realises 671113345 (dec_true fact1614) (dec_false fact1615) (dec_false fact1616)
    (dec_false fact1617) (dec_false fact1618) (dec_false fact1619) (dec_false fact1620) (dec_true
    fact1621) (dec_false fact1622) (dec_false fact1623) (dec_false fact1624) (dec_false fact1625)
    (dec_false fact1626) (dec_true fact1627) (dec_true fact1628) (dec_false fact1629) (dec_false
    fact1630) (dec_false fact1631) (dec_false fact1632) (dec_false fact1633) (dec_false fact1634)
    (dec_false fact1635) (dec_false fact1636) (dec_false fact1637) (dec_false fact1638) (dec_false
    fact1639) (dec_false fact1640) (dec_true fact1641) (dec_false fact1642) (dec_true fact1643)

/-- Existence of the indicated topological profile. -/
theorem existsRow984 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113345 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) ⊕ (ℝ)), inferInstance, realises984⟩
-- 000000010011011000000000000101: wedge(real-line, indiscrete-loop-blowup(poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness993 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) := ⟨fact1646,
    fact1648, fact1652, fact1654, fact1656, fact1657, fact1659, fact1661, fact1663, fact1665,
    fact1667, fact1669, fact1671, fact1673, fact1675, fact1677, fact1678, fact1681, fact1680,
    fact1683, fact1685, fact1687, fact1689, fact1691, fact1693, fact1695, fact1697, fact1699,
    fact1700, fact1702⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises993 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))) = (fun i ↦
    (671116416 : Nat).testBit i.val) :=
  Core.mk_realises 671116416 (dec_false fact1646) (dec_false fact1648) (dec_false fact1652)
    (dec_false fact1654) (dec_false fact1656) (dec_false fact1657) (dec_false fact1659) (dec_true
    fact1661) (dec_false fact1663) (dec_false fact1665) (dec_true fact1667) (dec_true fact1669)
    (dec_false fact1671) (dec_true fact1673) (dec_true fact1675) (dec_false fact1677) (dec_false
    fact1678) (dec_false fact1681) (dec_false fact1680) (dec_false fact1683) (dec_false fact1685)
    (dec_false fact1687) (dec_false fact1689) (dec_false fact1691) (dec_false fact1693) (dec_false
    fact1695) (dec_false fact1697) (dec_true fact1699) (dec_false fact1700) (dec_true fact1702)

/-- Existence of the indicated topological profile. -/
theorem existsRow993 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116416 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))), inferInstance, realises993⟩
-- 100000010011011000000000000101: wedge(poset-two-zeros, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness994 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (ℝ)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (ℝ))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (ℝ))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ))) := ⟨fact1703,
    fact1704, fact1705, fact1706, fact1707, fact1708, fact1709, fact1710, fact1711, fact1712,
    fact1713, fact1714, fact1715, fact1716, fact1717, fact1718, fact1720, fact1721, fact1719,
    fact1722, fact1723, fact1724, fact1725, fact1726, fact1727, fact1728, fact1729, fact1730,
    fact1731, fact1732⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises994 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (ℝ)) = (fun i ↦ (671116417 : Nat).testBit i.val) :=
  Core.mk_realises 671116417 (dec_true fact1703) (dec_false fact1704) (dec_false fact1705)
    (dec_false fact1706) (dec_false fact1707) (dec_false fact1708) (dec_false fact1709) (dec_true
    fact1710) (dec_false fact1711) (dec_false fact1712) (dec_true fact1713) (dec_true fact1714)
    (dec_false fact1715) (dec_true fact1716) (dec_true fact1717) (dec_false fact1718) (dec_false
    fact1720) (dec_false fact1721) (dec_false fact1719) (dec_false fact1722) (dec_false fact1723)
    (dec_false fact1724) (dec_false fact1725) (dec_false fact1726) (dec_false fact1727) (dec_false
    fact1728) (dec_false fact1729) (dec_true fact1730) (dec_false fact1731) (dec_true fact1732)

/-- Existence of the indicated topological profile. -/
theorem existsRow994 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116417 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros) (ℝ)), inferInstance,
    realises994⟩
-- 000000011011011000000000000101: wedge(real-line, open-extension(indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness996 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) := ⟨fact1733, fact1734, fact1735,
    fact1736, fact1737, fact1738, fact1739, fact1740, fact1741, fact1742, fact1743, fact1744,
    fact1745, fact1746, fact1747, fact1748, fact1750, fact1751, fact1749, fact1752, fact1753,
    fact1754, fact1755, fact1756, fact1757, fact1758, fact1759, fact1760, fact1761, fact1762⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises996 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) = (fun i ↦ (671116672 : Nat).testBit
    i.val) :=
  Core.mk_realises 671116672 (dec_false fact1733) (dec_false fact1734) (dec_false fact1735)
    (dec_false fact1736) (dec_false fact1737) (dec_false fact1738) (dec_false fact1739) (dec_true
    fact1740) (dec_true fact1741) (dec_false fact1742) (dec_true fact1743) (dec_true fact1744)
    (dec_false fact1745) (dec_true fact1746) (dec_true fact1747) (dec_false fact1748) (dec_false
    fact1750) (dec_false fact1751) (dec_false fact1749) (dec_false fact1752) (dec_false fact1753)
    (dec_false fact1754) (dec_false fact1755) (dec_false fact1756) (dec_false fact1757) (dec_false
    fact1758) (dec_false fact1759) (dec_true fact1760) (dec_false fact1761) (dec_true fact1762)

/-- Existence of the indicated topological profile. -/
theorem existsRow996 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116672 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))), inferInstance, realises996⟩
-- 000001111111011000000000000101: indiscrete-tail-blowup(real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness999 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ))))
    ∧ (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (ℝ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (ℝ)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (ℝ))) := ⟨fact1763, fact1764, fact1767, fact1768,
    fact1769, fact1770, fact1771, fact1772, fact1773, fact1774, fact1775, fact1765, fact1766,
    fact1776, fact1777, fact1778, fact1779, fact1780, fact1781, fact1782, fact1783, fact1784,
    fact1785, fact1786, fact1787, fact1788, fact1789, fact1790, fact1791, fact1792⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises999 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp (ℝ)) = (fun i ↦
    (671117280 : Nat).testBit i.val) :=
  Core.mk_realises 671117280 (dec_false fact1763) (dec_false fact1764) (dec_false fact1767)
    (dec_false fact1768) (dec_false fact1769) (dec_true fact1770) (dec_true fact1771) (dec_true
    fact1772) (dec_true fact1773) (dec_true fact1774) (dec_true fact1775) (dec_true fact1765)
    (dec_false fact1766) (dec_true fact1776) (dec_true fact1777) (dec_false fact1778) (dec_false
    fact1779) (dec_false fact1780) (dec_false fact1781) (dec_false fact1782) (dec_false fact1783)
    (dec_false fact1784) (dec_false fact1785) (dec_false fact1786) (dec_false fact1787) (dec_false
    fact1788) (dec_false fact1789) (dec_true fact1790) (dec_false fact1791) (dec_true fact1792)

/-- Existence of the indicated topological profile. -/
theorem existsRow999 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671117280 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (ℝ)), inferInstance, realises999⟩
-- 000001111111111000000000000101: indiscrete-loop-blowup(real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1009 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ))))
    ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (ℝ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℝ)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℝ))) := ⟨fact1793, fact1794, fact1797, fact1798,
    fact1799, fact1800, fact1801, fact1802, fact1803, fact1804, fact1805, fact1806, fact1807,
    fact1808, fact1795, fact1796, fact1809, fact1810, fact1811, fact1812, fact1813, fact1814,
    fact1815, fact1816, fact1817, fact1818, fact1819, fact1820, fact1821, fact1822⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1009 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (ℝ)) = (fun i ↦
    (671121376 : Nat).testBit i.val) :=
  Core.mk_realises 671121376 (dec_false fact1793) (dec_false fact1794) (dec_false fact1797)
    (dec_false fact1798) (dec_false fact1799) (dec_true fact1800) (dec_true fact1801) (dec_true
    fact1802) (dec_true fact1803) (dec_true fact1804) (dec_true fact1805) (dec_true fact1806)
    (dec_true fact1807) (dec_true fact1808) (dec_true fact1795) (dec_false fact1796) (dec_false
    fact1809) (dec_false fact1810) (dec_false fact1811) (dec_false fact1812) (dec_false fact1813)
    (dec_false fact1814) (dec_false fact1815) (dec_false fact1816) (dec_false fact1817) (dec_false
    fact1818) (dec_false fact1819) (dec_true fact1820) (dec_false fact1821) (dec_true fact1822)

/-- Existence of the indicated topological profile. -/
theorem existsRow1009 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671121376 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (ℝ)), inferInstance, realises1009⟩
-- 100000000000011100000000000101: sum(overlapping-interval, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1011 : (T0Space ((TopologyByExample.OverlappingInterval) ⊕ (ℝ))) ∧ (¬(T1Space
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OverlappingInterval) ⊕
    (ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(NormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OverlappingInterval) ⊕
    (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OverlappingInterval)
    ⊕ (ℝ))) ∧ (¬(CompactSpace ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)))) ∧ (ParacompactSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (ℝ))) := ⟨fact1823, fact1824, fact1825, fact1826,
    fact1827, fact1828, fact1829, fact1830, fact1831, fact1832, fact1834, fact1835, fact1836,
    fact1837, fact1838, fact1839, fact1840, fact1841, fact1842, fact1843, fact1844, fact1845,
    fact1846, fact1847, fact1848, fact1849, fact1850, fact1851, fact1852, fact1853⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1011 : Core.studyRow ((TopologyByExample.OverlappingInterval) ⊕ (ℝ)) = (fun i ↦
    (671145985 : Nat).testBit i.val) :=
  Core.mk_realises 671145985 (dec_true fact1823) (dec_false fact1824) (dec_false fact1825)
    (dec_false fact1826) (dec_false fact1827) (dec_false fact1828) (dec_false fact1829) (dec_false
    fact1830) (dec_false fact1831) (dec_false fact1832) (dec_false fact1834) (dec_false fact1835)
    (dec_false fact1836) (dec_true fact1837) (dec_true fact1838) (dec_true fact1839) (dec_false
    fact1840) (dec_false fact1841) (dec_false fact1842) (dec_false fact1843) (dec_false fact1844)
    (dec_false fact1845) (dec_false fact1846) (dec_false fact1847) (dec_false fact1848) (dec_false
    fact1849) (dec_false fact1850) (dec_true fact1851) (dec_false fact1852) (dec_true fact1853)

/-- Existence of the indicated topological profile. -/
theorem existsRow1011 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671145985 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OverlappingInterval) ⊕ (ℝ)), inferInstance, realises1011⟩
-- 100000000011111100000000000101: wedge(overlapping-interval, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1027 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (ℝ))) ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (ℝ)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ))) := ⟨fact1854, fact1855, fact1856, fact1857,
    fact1858, fact1859, fact1860, fact1861, fact1862, fact1863, fact1864, fact1865, fact1866,
    fact1867, fact1868, fact1869, fact1871, fact1872, fact1870, fact1873, fact1874, fact1875,
    fact1876, fact1877, fact1878, fact1879, fact1880, fact1881, fact1882, fact1883⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1027 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (ℝ)) = (fun i ↦ (671153153 : Nat).testBit i.val) :=
  Core.mk_realises 671153153 (dec_true fact1854) (dec_false fact1855) (dec_false fact1856)
    (dec_false fact1857) (dec_false fact1858) (dec_false fact1859) (dec_false fact1860) (dec_false
    fact1861) (dec_false fact1862) (dec_false fact1863) (dec_true fact1864) (dec_true fact1865)
    (dec_true fact1866) (dec_true fact1867) (dec_true fact1868) (dec_true fact1869) (dec_false
    fact1871) (dec_false fact1872) (dec_false fact1870) (dec_false fact1873) (dec_false fact1874)
    (dec_false fact1875) (dec_false fact1876) (dec_false fact1877) (dec_false fact1878) (dec_false
    fact1879) (dec_false fact1880) (dec_true fact1881) (dec_false fact1882) (dec_true fact1883)

/-- Existence of the indicated topological profile. -/
theorem existsRow1027 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153153 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval) (ℝ)), inferInstance,
    realises1027⟩
-- 000001110000000000000010000101: sum(rational-sequence-compactification, odd-even)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1108 : (¬(T0Space ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(T2Space ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(T25Space ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤))) ∧ (CompletelyRegularSpace
    ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(PreconnectedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕
    (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (ZeroDimensionalSpace ((OnePoint TopologyByExample.RationalSequence)
    ⊕ (ℕ × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.RationalSequence) ⊕
    (ℕ × WithTopology Bool ⊤))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.RationalSequence) ⊕
    (ℕ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace ((OnePoint TopologyByExample.RationalSequence)
    ⊕ (ℕ × WithTopology Bool ⊤))) := ⟨fact1884, fact1885, fact1886, fact1887, fact1888, fact1889,
    fact1890, fact1891, fact1892, fact1893, fact1896, fact1897, fact1898, fact1899, fact1902,
    fact1903, fact1904, fact1905, fact1906, fact1907, fact1908, fact1909, fact1894, fact1910,
    fact1911, fact1912, fact1913, fact1914, fact1915, fact1917⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1108 : Core.studyRow ((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ ×
    WithTopology Bool ⊤)) = (fun i ↦ (675283168 : Nat).testBit i.val) :=
  Core.mk_realises 675283168 (dec_false fact1884) (dec_false fact1885) (dec_false fact1886)
    (dec_false fact1887) (dec_false fact1888) (dec_true fact1889) (dec_true fact1890) (dec_true
    fact1891) (dec_false fact1892) (dec_false fact1893) (dec_false fact1896) (dec_false fact1897)
    (dec_false fact1898) (dec_false fact1899) (dec_false fact1902) (dec_false fact1903) (dec_false
    fact1904) (dec_false fact1905) (dec_false fact1906) (dec_false fact1907) (dec_false fact1908)
    (dec_false fact1909) (dec_true fact1894) (dec_false fact1910) (dec_false fact1911) (dec_false
    fact1912) (dec_false fact1913) (dec_true fact1914) (dec_false fact1915) (dec_true fact1917)

/-- Existence of the indicated topological profile. -/
theorem existsRow1108 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (675283168 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.RationalSequence) ⊕ (ℕ × WithTopology Bool ⊤)), inferInstance,
    realises1108⟩
-- 111111110000000000011111000101: sum(appert-space, rational-sequence-compactification)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1131 : (T0Space ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T1Space ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T2Space ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T25Space ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧ (RegularSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (NormalSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Appert) ⊕
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.Appert) ⊕
    (OnePoint TopologyByExample.RationalSequence))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (ZeroDimensionalSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧ (¬(CompactSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (ParacompactSpace ((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)))
    := ⟨fact1918, fact1919, fact1920, fact1921, fact1922, fact1923, fact1924, fact1925, fact1926,
    fact1927, fact1930, fact1933, fact1934, fact1935, fact1936, fact1937, fact1938, fact1941,
    fact1932, fact1942, fact1928, fact1943, fact1944, fact1931, fact1929, fact1945, fact1946,
    fact1947, fact1940, fact1939⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1131 : Core.studyRow ((TopologyByExample.Appert) ⊕ (OnePoint
    TopologyByExample.RationalSequence)) = (fun i ↦ (687341823 : Nat).testBit i.val) :=
  Core.mk_realises 687341823 (dec_true fact1918) (dec_true fact1919) (dec_true fact1920) (dec_true
    fact1921) (dec_true fact1922) (dec_true fact1923) (dec_true fact1924) (dec_true fact1925)
    (dec_false fact1926) (dec_false fact1927) (dec_false fact1930) (dec_false fact1933) (dec_false
    fact1934) (dec_false fact1935) (dec_false fact1936) (dec_false fact1937) (dec_false fact1938)
    (dec_false fact1941) (dec_false fact1932) (dec_true fact1942) (dec_true fact1928) (dec_true
    fact1943) (dec_true fact1944) (dec_true fact1931) (dec_false fact1929) (dec_false fact1945)
    (dec_false fact1946) (dec_true fact1947) (dec_false fact1940) (dec_true fact1939)

/-- Existence of the indicated topological profile. -/
theorem existsRow1131 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (687341823 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (OnePoint TopologyByExample.RationalSequence)), inferInstance,
    realises1131⟩
-- 111111111100000000000000010101: sum(unit-interval, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1134 : (T0Space ((unitInterval) ⊕ (ℚ))) ∧ (T1Space ((unitInterval) ⊕ (ℚ))) ∧
    (T2Space ((unitInterval) ⊕ (ℚ))) ∧ (T25Space ((unitInterval) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕ (ℚ))) ∧ (RegularSpace
    ((unitInterval) ⊕ (ℚ))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕ (ℚ))) ∧ (NormalSpace
    ((unitInterval) ⊕ (ℚ))) ∧ (CompletelyNormalSpace ((unitInterval) ⊕ (ℚ))) ∧
    (PerfectlyNormalSpace ((unitInterval) ⊕ (ℚ))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((unitInterval) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TotallyDisconnectedSpace ((unitInterval) ⊕ (ℚ)))) ∧ (¬(TotallySeparatedSpace ((unitInterval)
    ⊕ (ℚ)))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((unitInterval) ⊕ (ℚ)))) ∧ (TopologicalSpace.MetrizableSpace ((unitInterval) ⊕ (ℚ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕ (ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕ (ℚ))) ∧ (¬(CompactSpace
    ((unitInterval) ⊕ (ℚ)))) ∧ (ParacompactSpace ((unitInterval) ⊕ (ℚ))) := ⟨fact1948, fact1949,
    fact1950, fact1951, fact1952, fact1953, fact1954, fact1955, fact1956, fact1957, fact1959,
    fact1960, fact1961, fact1962, fact1963, fact1964, fact1965, fact1967, fact1968, fact1966,
    fact1969, fact1970, fact1971, fact1972, fact1973, fact1974, fact1975, fact1976, fact1977,
    fact1978⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1134 : Core.studyRow ((unitInterval) ⊕ (ℚ)) = (fun i ↦ (704644095 : Nat).testBit
    i.val) :=
  Core.mk_realises 704644095 (dec_true fact1948) (dec_true fact1949) (dec_true fact1950) (dec_true
    fact1951) (dec_true fact1952) (dec_true fact1953) (dec_true fact1954) (dec_true fact1955)
    (dec_true fact1956) (dec_true fact1957) (dec_false fact1959) (dec_false fact1960) (dec_false
    fact1961) (dec_false fact1962) (dec_false fact1963) (dec_false fact1964) (dec_false fact1965)
    (dec_false fact1967) (dec_false fact1968) (dec_false fact1966) (dec_false fact1969) (dec_false
    fact1970) (dec_false fact1971) (dec_false fact1972) (dec_false fact1973) (dec_true fact1974)
    (dec_false fact1975) (dec_true fact1976) (dec_false fact1977) (dec_true fact1978)

/-- Existence of the indicated topological profile. -/
theorem existsRow1134 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704644095 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (ℚ)), inferInstance, realises1134⟩
-- 111111111111100000000000010101: uniform-cone(rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1136 : (T0Space (TopologyByExample.UniformCone (ℚ))) ∧ (T1Space
    (TopologyByExample.UniformCone (ℚ))) ∧ (T2Space (TopologyByExample.UniformCone (ℚ))) ∧
    (T25Space (TopologyByExample.UniformCone (ℚ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (RegularSpace (TopologyByExample.UniformCone (ℚ))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone (ℚ))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (CompletelyNormalSpace (TopologyByExample.UniformCone
    (ℚ))) ∧ (PerfectlyNormalSpace (TopologyByExample.UniformCone (ℚ))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (ℚ)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone (ℚ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (ℚ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.UniformCone (ℚ)))) ∧ (TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (ℚ))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone (ℚ)))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone (ℚ))) := ⟨fact1979, fact1980, fact1981,
    fact1982, fact1983, fact1984, fact1985, fact1986, fact1988, fact1987, fact1990, fact1989,
    fact1991, fact1992, fact1993, fact1994, fact1995, fact1996, fact1997, fact1999, fact2003,
    fact2004, fact2002, fact2005, fact2007, fact2010, fact2011, fact2012, fact2013, fact2014⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1136 : Core.studyRow (TopologyByExample.UniformCone (ℚ)) = (fun i ↦ (704651263 :
    Nat).testBit i.val) :=
  Core.mk_realises 704651263 (dec_true fact1979) (dec_true fact1980) (dec_true fact1981) (dec_true
    fact1982) (dec_true fact1983) (dec_true fact1984) (dec_true fact1985) (dec_true fact1986)
    (dec_true fact1988) (dec_true fact1987) (dec_true fact1990) (dec_true fact1989) (dec_true
    fact1991) (dec_false fact1992) (dec_false fact1993) (dec_false fact1994) (dec_false fact1995)
    (dec_false fact1996) (dec_false fact1997) (dec_false fact1999) (dec_false fact2003) (dec_false
    fact2004) (dec_false fact2002) (dec_false fact2005) (dec_false fact2007) (dec_true fact2010)
    (dec_false fact2011) (dec_true fact2012) (dec_false fact2013) (dec_true fact2014)

/-- Existence of the indicated topological profile. -/
theorem existsRow1136 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704651263 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (ℚ)), inferInstance, realises1136⟩
-- 111111111100000000011000010101: punctured-knaster-kuratowski-fan

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1147 : (T0Space TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (T1Space
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (T2Space
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (T25Space
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.PuncturedKnasterKuratowskiFan)
    ∧ (RegularSpace TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (CompletelyRegularSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (NormalSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (CompletelyNormalSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (PerfectlyNormalSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (¬(PreconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.PuncturedKnasterKuratowskiFan))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (TotallyDisconnectedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (¬(DiscreteTopology
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.PuncturedKnasterKuratowskiFan) ∧
    (¬(CompactSpace TopologyByExample.PuncturedKnasterKuratowskiFan)) ∧ (ParacompactSpace
    TopologyByExample.PuncturedKnasterKuratowskiFan) := ⟨fact815, fact814, fact821, fact826,
    fact825, fact831, fact2018, fact2016, fact2020, fact2019, fact2023, fact2024, fact2025,
    fact2026, fact2027, fact2028, fact2029, fact2030, fact2031, fact853, fact813, fact858,
    fact2032, fact2035, fact2022, fact820, fact2021, fact2037, fact2038, fact2015⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1147 : Core.studyRow (TopologyByExample.PuncturedKnasterKuratowskiFan) = (fun i ↦
    (706216959 : Nat).testBit i.val) :=
  Core.mk_realises 706216959 (dec_true fact815) (dec_true fact814) (dec_true fact821) (dec_true
    fact826) (dec_true fact825) (dec_true fact831) (dec_true fact2018) (dec_true fact2016)
    (dec_true fact2020) (dec_true fact2019) (dec_false fact2023) (dec_false fact2024) (dec_false
    fact2025) (dec_false fact2026) (dec_false fact2027) (dec_false fact2028) (dec_false fact2029)
    (dec_false fact2030) (dec_false fact2031) (dec_true fact853) (dec_true fact813) (dec_false
    fact858) (dec_false fact2032) (dec_false fact2035) (dec_false fact2022) (dec_true fact820)
    (dec_false fact2021) (dec_true fact2037) (dec_false fact2038) (dec_true fact2015)

/-- Existence of the indicated topological profile. -/
theorem existsRow1147 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (706216959 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PuncturedKnasterKuratowskiFan), inferInstance, realises1147⟩
-- 111111111100000000011110010101: rationals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1149 : (T0Space ℚ) ∧ (T1Space ℚ) ∧ (T2Space ℚ) ∧ (T25Space ℚ) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ℚ) ∧ (RegularSpace ℚ) ∧ (CompletelyRegularSpace
    ℚ) ∧ (NormalSpace ℚ) ∧ (CompletelyNormalSpace ℚ) ∧ (PerfectlyNormalSpace ℚ) ∧
    (¬(PreconnectedSpace ℚ)) ∧ (¬(TopologyByExample.PathPreconnectedSpace ℚ)) ∧
    (¬(TopologyByExample.ArcConnectedSpace ℚ)) ∧ (¬(LocallyConnectedSpace ℚ)) ∧
    (¬(LocallyPathConnectedSpace ℚ)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ℚ)) ∧
    (¬(TopologyByExample.BiconnectedSpace ℚ)) ∧ (¬(TopologyByExample.HasDispersionPoint ℚ)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ℚ)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ℚ) ∧ (TotallyDisconnectedSpace ℚ) ∧
    (TotallySeparatedSpace ℚ) ∧ (ZeroDimensionalSpace ℚ) ∧ (¬(TopologyByExample.ScatteredSpace ℚ))
    ∧ (¬(DiscreteTopology ℚ)) ∧ (TopologicalSpace.MetrizableSpace ℚ) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ℚ)) ∧
    (TopologyByExample.CountablyMetacompactSpace ℚ) ∧ (¬(CompactSpace ℚ)) ∧ (ParacompactSpace ℚ) :=
    ⟨Shared03.fact784, Shared03.fact760, Shared03.fact759, Shared03.fact1060, Shared03.fact1057,
    Shared03.fact780, Shared03.fact782, Shared03.fact779, Shared03.fact1052, Shared03.fact1051,
    fact1372, fact1375, fact1374, Shared03.fact794, Shared03.fact791, Shared03.fact790, fact2039,
    fact2041, fact1275, Shared03.fact1059, Shared03.fact786, Shared03.fact785, Shared03.fact783,
    Shared03.fact804, Shared03.fact789, Shared03.fact758, Shared03.fact1050, Shared03.fact1054,
    Shared03.fact770, Shared03.fact778⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1149 : Core.studyRow (ℚ) = (fun i ↦ (712508415 : Nat).testBit i.val) :=
  Core.mk_realises 712508415 (dec_true Shared03.fact784) (dec_true Shared03.fact760) (dec_true
    Shared03.fact759) (dec_true Shared03.fact1060) (dec_true Shared03.fact1057) (dec_true
    Shared03.fact780) (dec_true Shared03.fact782) (dec_true Shared03.fact779) (dec_true
    Shared03.fact1052) (dec_true Shared03.fact1051) (dec_false fact1372) (dec_false fact1375)
    (dec_false fact1374) (dec_false Shared03.fact794) (dec_false Shared03.fact791) (dec_false
    Shared03.fact790) (dec_false fact2039) (dec_false fact2041) (dec_false fact1275) (dec_true
    Shared03.fact1059) (dec_true Shared03.fact786) (dec_true Shared03.fact785) (dec_true
    Shared03.fact783) (dec_false Shared03.fact804) (dec_false Shared03.fact789) (dec_true
    Shared03.fact758) (dec_false Shared03.fact1050) (dec_true Shared03.fact1054) (dec_false
    Shared03.fact770) (dec_true Shared03.fact778)

/-- Existence of the indicated topological profile. -/
theorem existsRow1149 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (712508415 : Nat).testBit i.val) :=
  ⟨(ℚ), inferInstance, realises1149⟩
-- 111111111110000000000000011101: wedge(real-line, pseudo-arc)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12
