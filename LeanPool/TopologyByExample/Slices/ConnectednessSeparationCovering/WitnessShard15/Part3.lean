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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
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
public import LeanPool.TopologyByExample.Spaces.SolomonCovering
public import LeanPool.TopologyByExample.Spaces.SolomonFamilies
public import LeanPool.TopologyByExample.Spaces.SolomonScattered
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.StationaryGraphQuotients
public import LeanPool.TopologyByExample.Spaces.SwingleProfiles
public import LeanPool.TopologyByExample.Spaces.T1NonLocallyConnectedBiconnected
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.ThomasCorkscrew
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
import LeanPool.TopologyByExample.Spaces.UltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.UltrafilterCorkscrewTreeSpaces
public import LeanPool.TopologyByExample.Spaces.UltrafilterRudinDowker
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
import LeanPool.TopologyByExample.Theorems.UltrafilterAttachmentTransfers
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard15.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic1 _ _ fact2352 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic47 _ _ Shared01.fact715 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic0 _ _ fact2347 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(DiscreteTopology (sp24)) :=
  propLogic0 _ _ fact2362 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic0 _ _ fact2351 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic0 _ _ fact2374 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic43 _ _ _ Shared01.fact715 fact1103
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : CompactSpace (sp58) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : CompactSpace (sp24) :=
  propLogic43 _ _ _ Shared01.fact715 fact2377 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ParacompactSpace (sp24) :=
  propLogic45 _ _ _ Shared01.fact715 fact1940
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : T0Space (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared01.fact727 Shared01.fact728
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(T1Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1067 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(T2Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1069 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(T25Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1071
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1073
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(RegularSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1075
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1077
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : NormalSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact392 Shared01.fact723
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : CompletelyNormalSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact375 Shared01.fact713
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1910
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : PreconnectedSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact383 Shared01.fact714
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact397 Shared01.fact724
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TopologyByExample.ArcConnectedSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact396 Shared01.fact708
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(LocallyConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared01.fact722
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1086
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1088
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic8 _ _ _ fact2391 fact2396 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp5)))

private theorem fact2398 : ¬(TopologyByExample.UltraconnectedSpace (sp5)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared00.fact1065
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic141 _ _ _ _ fact2391 fact2394 fact2398 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp5)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1922
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1924
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1926
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1928
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1930
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(DiscreteTopology (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1932
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1934
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact715 fact1936
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact387 fact1103
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : CompactSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact378 fact2377
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ParacompactSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact715 Shared03.fact394 fact1940
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(T0Space (sp0)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(T1Space (sp0)) :=
  propLogic1 _ _ fact2411 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(T2Space (sp0)) :=
  propLogic1 _ _ fact2412 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(T25Space (sp0)) :=
  propLogic1 _ _ fact2413 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic0 _ _ fact2414 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : RegularSpace (sp0) :=
  propLogic81 _ _ _ fact2233 fact2242 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : CompletelyRegularSpace (sp0) :=
  propLogic61 _ _ _ fact2233 fact2244 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : NormalSpace (sp0) :=
  propLogic81 _ _ _ fact2233 fact2246 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : CompletelyNormalSpace (sp0) :=
  propLogic61 _ _ _ fact2233 fact2248 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic84 _ _ _ fact2233 fact2250 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : PreconnectedSpace (sp0) :=
  propLogic61 _ _ _ fact2233 fact2252 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic81 _ _ _ fact2233 fact2236 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact454 Shared03.fact396
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : TopologyByExample.ArcConnectedSpace (sp0) :=
  propLogic61 _ _ _ fact2233 fact2423 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(LocallyConnectedSpace (sp0)) :=
  propLogic84 _ _ _ fact2233 fact2254 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic84 _ _ _ fact2233 fact2256
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic24 _ _ fact2233 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact2428 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(TopologyByExample.StronglyConnectedSpace (sp0)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic0 _ _ fact2431 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic1 _ _ fact2432 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic0 _ _ fact2411 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(DiscreteTopology (sp0)) :=
  propLogic0 _ _ fact2425 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic0 _ _ fact2420 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic0 _ _ fact2437 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : TopologyByExample.CountablyMetacompactSpace (sp0) :=
  propLogic61 _ _ _ fact2233 fact2270
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : CompactSpace (sp0) :=
  propLogic61 _ _ _ fact2233 fact2272 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ParacompactSpace (sp0) :=
  propLogic81 _ _ _ fact2233 fact2274 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : T0Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact941 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : T1Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact657 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : T2Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared01.fact890 Shared03.fact370
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : T25Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact666 Shared00.fact1066
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : TopologyByExample.FunctionallyHausdorffSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact636 Shared00.fact1052
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.WarsawCircle)))

private theorem condition2448 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h4788 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h4788

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h4789 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition2448
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact437 Shared03.fact383
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact2449 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(DiscreteTopology (sp18)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : PerfectlyNormalSpace (sp50) :=
  propLogic45 _ _ _ Shared03.fact373 Shared03.fact374
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic45 _ _ _ Shared03.fact373 Shared03.fact397
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : TopologyByExample.ArcConnectedSpace (sp50) :=
  propLogic43 _ _ _ Shared03.fact373 Shared03.fact396
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic46 _ _ _ Shared03.fact373 Shared02.fact896
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic47 _ _ Shared03.fact373
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  propLogic47 _ _ Shared03.fact373
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic47 _ _ Shared03.fact373
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic0 _ _ fact2466 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic1 _ _ fact2467 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic47 _ _ Shared03.fact373 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic0 _ _ Shared00.fact412 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(DiscreteTopology (sp50)) :=
  propLogic0 _ _ Shared00.fact419 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic0 _ _ Shared00.fact414 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic0 _ _ fact2472 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : T0Space (sp17) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact787 fact1158
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : T1Space (sp17) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact788 fact1155
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(T2Space (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact743 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(T25Space (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact766
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact767
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(RegularSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact781
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact759
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(NormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact772 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact754
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact777
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : PreconnectedSpace (sp17) :=
  propLogic70 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact761 fact1170
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : TopologyByExample.PathPreconnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact774 fact1169
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared02.fact768 fact1157 fact1173 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : LocallyConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact771 fact1177
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : LocallyPathConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact770 fact1176
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

private theorem condition2490 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := by
  have h4872 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle :=
    TopologyByExample.OpcHewittStarDoubledCircle.nontrivial
  exact h4872

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  have _h4873 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := condition2490
  propLogic69 _ _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact761 fact1170 fact1183
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact2491 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared02.fact768 fact1157 fact1181
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact792
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact789
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact794
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact796
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact786
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(DiscreteTopology (sp17)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact765
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact744
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact745
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic70 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact764 fact1199
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : CompactSpace (sp17) :=
  propLogic70 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact741 fact1196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ParacompactSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared02.fact768 fact1157 Shared02.fact773 fact2231
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(T0Space (sp60)) :=
  propLogic47 _ _ Shared01.fact1107 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(T1Space (sp60)) :=
  propLogic1 _ _ fact2505 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : TopologyByExample.PathPreconnectedSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1113
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic24 _ _ Shared01.fact1107 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(T2Space (sp60)) :=
  propLogic10 _ _ _ fact2507 fact2508 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(T25Space (sp60)) :=
  propLogic1 _ _ fact2509 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic0 _ _ fact2510 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : RegularSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1091
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : CompletelyRegularSpace (sp60) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1092
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : NormalSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1111
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : CompletelyNormalSpace (sp60) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1090
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : PerfectlyNormalSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1096
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : PreconnectedSpace (sp60) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1094
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : LocallyConnectedSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1109
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : LocallyPathConnectedSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1110
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic47 _ _ Shared01.fact1107
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic24 _ _ Shared01.fact1107 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X
    := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact2521 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  propLogic47 _ _ Shared01.fact1107
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  propLogic47 _ _ Shared01.fact1107
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic0 _ _ fact2524 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic1 _ _ fact2509 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic47 _ _ Shared01.fact1107 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic0 _ _ fact2505 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(DiscreteTopology (sp60)) :=
  propLogic0 _ _ fact2527 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic0 _ _ fact2509 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic0 _ _ fact2530 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1098
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : CompactSpace (sp60) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1085
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ParacompactSpace (sp60) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1112
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(T0Space (sp59)) :=
  propLogic47 _ _ Shared01.fact1107 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(T1Space (sp59)) :=
  propLogic1 _ _ fact2535 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : LocallyPathConnectedSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1110
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic47 _ _ Shared01.fact1107
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(T2Space (sp59)) :=
  propLogic10 _ _ _ fact2537 fact2538 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(T25Space (sp59)) :=
  propLogic1 _ _ fact2539 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic0 _ _ fact2540 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : RegularSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1091
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : CompletelyRegularSpace (sp59) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1092
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : NormalSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1111
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : CompletelyNormalSpace (sp59) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1090
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : PerfectlyNormalSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1096
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : PreconnectedSpace (sp59) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1094
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1113
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1080
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : LocallyConnectedSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1109
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic24 _ _ Shared01.fact1107 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact2551 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  propLogic47 _ _ Shared01.fact1107
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic47 _ _ Shared01.fact1107
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic0 _ _ fact2554 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic1 _ _ fact2539 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic47 _ _ Shared01.fact1107 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic0 _ _ fact2535 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(DiscreteTopology (sp59)) :=
  propLogic0 _ _ fact2557 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic0 _ _ fact2539 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic0 _ _ fact2560 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1098
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : CompactSpace (sp59) :=
  propLogic43 _ _ _ Shared01.fact1107 Shared01.fact1085
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ParacompactSpace (sp59) :=
  propLogic45 _ _ _ Shared01.fact1107 Shared01.fact1112
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(T0Space (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.Telophase)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(T1Space (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.Telophase)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(T2Space (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact809 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.Telophase)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(T25Space (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp9)) :=
  propLogic173 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(RegularSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(CompletelyRegularSpace (sp9)) :=
  propLogic173 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(NormalSpace (sp9)) :=
  propLogic149 _ _ _ _ _ fact1157 Shared00.fact782 fact2208 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.Telophase)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(CompletelyNormalSpace TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2208 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(CompletelyNormalSpace (sp9)) :=
  propLogic111 _ _ _ _ _ fact1157 Shared00.fact782 fact2573
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(PerfectlyNormalSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : PreconnectedSpace (sp9) :=
  propLogic109 _ _ _ _ _ fact1157 Shared00.fact782 fact1170 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : TopologyByExample.PathPreconnectedSpace (sp9) :=
  propLogic113 _ _ _ _ _ fact1157 Shared00.fact782 fact1169 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(TopologyByExample.ArcConnectedSpace (sp9)) :=
  propLogic111 _ _ _ _ _ fact1157 Shared00.fact782 fact1173 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.Telophase)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : LocallyConnectedSpace (sp9) :=
  propLogic113 _ _ _ _ _ fact1157 Shared00.fact782 fact1177 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : LocallyPathConnectedSpace (sp9) :=
  propLogic113 _ _ _ _ _ fact1157 Shared00.fact782 fact1176 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : TopologyByExample.LocallyArcConnectedSpace (sp9) :=
  propLogic113 _ _ _ _ _ fact1157 Shared00.fact782 fact1175 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(TopologyByExample.BiconnectedSpace (sp9)) :=
  propLogic196 _ _ _ fact2565 fact2574 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp9)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(TopologyByExample.StronglyConnectedSpace (sp9)) :=
  propLogic149 _ _ _ _ _ fact1157 Shared00.fact782 fact1181
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(TopologyByExample.HasDispersionPoint (sp9)) :=
  propLogic8 _ _ _ fact2579 fact2583 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp9)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(TotallyDisconnectedSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(TotallySeparatedSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(ZeroDimensionalSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(TopologyByExample.ScatteredSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(DiscreteTopology (sp9)) :=
  propLogic173 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TopologicalSpace.MetrizableSpace (sp9)) :=
  propLogic112 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp9)) :=
  propLogic173 _ _ _ _ _ fact1157 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : TopologyByExample.CountablyMetacompactSpace (sp9) :=
  propLogic109 _ _ _ _ _ fact1157 Shared00.fact782 fact1199 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : CompactSpace (sp9) :=
  propLogic109 _ _ _ _ _ fact1157 Shared00.fact782 fact1196 Shared00.fact769
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ParacompactSpace (sp9) :=
  propLogic113 _ _ _ _ _ fact1157 Shared00.fact782 fact2231 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : T0Space (sp26) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact755 fact1158
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(T1Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(T2Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact765 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(T25Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact769
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(RegularSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact738
    («conditional_rule.wedge-regular» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(NormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : PreconnectedSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact747 fact1170
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact746 fact1169
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic71 _ _ _ _ _ Shared01.fact757 fact1157 fact1173 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : LocallyConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact759 fact1177
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : LocallyPathConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact760 fact1176
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : TopologyByExample.LocallyArcConnectedSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact730 fact1175
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic74 _ _ _ _ _ Shared01.fact757 fact1157 fact1181
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic8 _ _ _ fact2607 fact2612 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic8 _ _ _ fact2609 fact2612 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(DiscreteTopology (sp26)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact750 fact1199
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : CompactSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact736 fact1196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ParacompactSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared01.fact757 fact1157 Shared01.fact762 fact2231
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(PerfectlyNormalSpace TopologyByExample.Telophase) :=
  propLogic1 _ _ fact2573 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.Telophase)))

private theorem fact2627 : ¬(Subsingleton TopologyByExample.Telophase) :=
  propLogic1 _ _ fact1173 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Telophase) :=
  propLogic48 _ _ _ fact1169 fact2627 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(TotallyDisconnectedSpace TopologyByExample.Telophase) :=
  propLogic9 _ _ _ fact1170 fact2627 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ¬(TotallySeparatedSpace TopologyByExample.Telophase) :=
  propLogic1 _ _ fact2197 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.Telophase)))

private theorem fact2631 : LocallyCompactSpace TopologyByExample.Telophase :=
    TopologyByExample.DomainTheorySeedValues.telophase_locallyCompactSpace

private theorem fact2632 : ¬(PrespectralSpace TopologyByExample.Telophase) :=
    TopologyByExample.DomainTheorySeedValues.telophase_not_prespectralSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(ZeroDimensionalSpace TopologyByExample.Telophase) :=
  propLogic10 _ _ _ fact2631 fact2632 (fun _ _ ↦
    «conditional_rule.zero-dimensional-locally-compact-implies-compact-open-basis» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.Telophase) :=
  propLogic11 _ _ _ fact1169 fact1181 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(DiscreteTopology TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2633 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2197 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2636 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(T0Space (sp25)) :=
  propLogic13 _ _ Shared00.fact412 («conditional_rule.open-extension-t0» (X := (sp50)))

private theorem condition2639 : Nonempty (sp50) := by
  have h5166 : Nonempty (sp50) := inferInstance
  exact h5166

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(T1Space (sp25)) :=
  have _h5167 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(T2Space (sp25)) :=
  have _h5170 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(T25Space (sp25)) :=
  have _h5173 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  have _h5176 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(RegularSpace (sp25)) :=
  have _h5179 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(CompletelyRegularSpace (sp25)) :=
  have _h5182 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : NormalSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : CompletelyNormalSpace (sp25) :=
  propLogic14 _ _ Shared00.fact400 («conditional_rule.open-extension-completely-normal» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(PerfectlyNormalSpace (sp25)) :=
  have _h5189 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : PreconnectedSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : TopologyByExample.PathPreconnectedSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : TopologyByExample.ArcConnectedSpace (sp25) :=
  propLogic91 _ _ _ fact2462 fact2466
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic13 _ _ Shared00.fact419 («conditional_rule.open-extension-locally-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic13 _ _ fact2463 («conditional_rule.open-extension-locally-path-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic129 _ _ _ fact2464 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  propLogic182 _ _ _ Shared00.fact407 Shared00.fact395
    («conditional_rule.open-extension-biconnected-reflection» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic62 _ _ fact2467 («conditional_rule.open-extension-dispersion-point» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : TopologyByExample.StronglyConnectedSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  have _h5210 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : ¬(TotallyDisconnectedSpace (sp25)) :=
  have _h5213 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : ¬(TotallySeparatedSpace (sp25)) :=
  have _h5216 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ¬(ZeroDimensionalSpace (sp25)) :=
  have _h5219 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic13 _ _ fact2470 («conditional_rule.open-extension-scattered» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(DiscreteTopology (sp25)) :=
  have _h5224 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  have _h5227 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  have _h5230 : Nonempty (sp50) := condition2639
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (sp50)))

private theorem fact2666 : TopologyByExample.CountablyParacompactSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic3 _ _ fact2666 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : CompactSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ParacompactSpace (sp25) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic223 _ _ _ Shared03.fact383 Shared00.fact1049
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : TopologyByExample.StronglyConnectedSpace (sp58) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : T0Space (sp61) :=
  propLogic26 _ _ Shared01.fact1119 («conditional_rule.closed-extension-t0» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(T1Space (sp61)) :=
  have _h5247 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(T2Space (sp61)) :=
  have _h5250 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(T25Space (sp61)) :=
  propLogic1 _ _ fact2674 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic0 _ _ fact2675 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(RegularSpace (sp61)) :=
  have _h5257 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic0 _ _ fact2677 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp61)))

private theorem fact2679 : PreirreducibleSpace (sp61) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : TopologyByExample.StronglyConnectedSpace (sp61) :=
  propLogic4 _ _ fact2679 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp61)))

private theorem fact2681 : ¬(TopologyByExample.UltraconnectedSpace unitInterval) :=
  propLogic1 _ _ Shared01.fact1118 (fun _ ↦
    «conditional_rule.ultraconnected-implies-strongly-connected» (X := (unitInterval)))

private theorem fact2682 : ¬(TopologyByExample.UltraconnectedSpace (sp61)) :=
  propLogic23 _ _ fact2681 («conditional_rule.closed-extension-ultraconnected» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(NormalSpace (sp61)) :=
  propLogic8 _ _ _ fact2680 fact2682 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp61)))

private theorem fact2684 : ¬(PreirreducibleSpace unitInterval) :=
  propLogic38 _ _ _ Shared01.fact1104 Shared01.fact1117 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X := (unitInterval)))

private theorem fact2685 : ¬(TopologyByExample.HereditarilyConnectedSpace unitInterval) :=
  propLogic0 _ _ fact2684 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (unitInterval)))

private theorem fact2686 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp61)) :=
  propLogic23 _ _ fact2685 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic2 _ _ _ fact2679 fact2686 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(PerfectlyNormalSpace (sp61)) :=
  have _h5280 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : TopologyByExample.PathPreconnectedSpace (sp61) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : PreconnectedSpace (sp61) :=
  propLogic3 _ _ fact2689 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  have _h5287 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : LocallyPathConnectedSpace (sp61) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : LocallyConnectedSpace (sp61) :=
  propLogic3 _ _ fact2692 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  have _h5294 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic223 _ _ _ Shared01.fact1094 Shared01.fact1084
    («conditional_rule.closed-extension-biconnected-reflection» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic62 _ _ Shared01.fact1120 («conditional_rule.closed-extension-dispersion-point» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic1 _ _ fact2673 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(TotallyDisconnectedSpace (sp61)) :=
  have _h5303 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ¬(TotallySeparatedSpace (sp61)) :=
  have _h5306 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(ZeroDimensionalSpace (sp61)) :=
  have _h5309 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic23 _ _ Shared01.fact1115 («conditional_rule.closed-extension-scattered» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(DiscreteTopology (sp61)) :=
  propLogic0 _ _ fact2700 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic0 _ _ fact2674 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic0 _ _ fact2703 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp61)))

private theorem fact2705 : CountablyCompactSpace (sp61) :=
  propLogic26 _ _ Shared01.fact1095 («conditional_rule.closed-extension-countably-compact» (X :=
    (unitInterval)))

private theorem fact2706 : TopologyByExample.CountablyParacompactSpace (sp61) :=
  propLogic4 _ _ fact2705 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic3 _ _ fact2706 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : CompactSpace (sp61) :=
  propLogic26 _ _ Shared01.fact1085 («conditional_rule.closed-extension-compact» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ParacompactSpace (sp61) :=
  propLogic4 _ _ fact2708 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(T0Space (sp34)) :=
  propLogic13 _ _ fact2535 («conditional_rule.open-extension-t0» (X := (sp59)))

private theorem condition2711 : Nonempty (sp59) := by
  have h5332 : Nonempty (sp59) := inferInstance
  exact h5332

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(T1Space (sp34)) :=
  have _h5333 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(T2Space (sp34)) :=
  have _h5336 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : ¬(T25Space (sp34)) :=
  have _h5339 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  have _h5342 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : ¬(RegularSpace (sp34)) :=
  have _h5345 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(CompletelyRegularSpace (sp34)) :=
  have _h5348 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : NormalSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : CompletelyNormalSpace (sp34) :=
  propLogic14 _ _ fact2545 («conditional_rule.open-extension-completely-normal» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : ¬(PerfectlyNormalSpace (sp34)) :=
  have _h5355 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : PreconnectedSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : TopologyByExample.PathPreconnectedSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : TopologyByExample.ArcConnectedSpace (sp34) :=
  propLogic91 _ _ _ fact2549 fact2554
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : LocallyConnectedSpace (sp34) :=
  propLogic14 _ _ fact2550 («conditional_rule.open-extension-locally-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : LocallyPathConnectedSpace (sp34) :=
  propLogic14 _ _ fact2537 («conditional_rule.open-extension-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic129 _ _ _ fact2538 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic182 _ _ _ fact2547 fact2551 («conditional_rule.open-extension-biconnected-reflection» (X
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic62 _ _ fact2555 («conditional_rule.open-extension-dispersion-point» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : TopologyByExample.StronglyConnectedSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  have _h5376 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(TotallyDisconnectedSpace (sp34)) :=
  have _h5379 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(TotallySeparatedSpace (sp34)) :=
  have _h5382 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(ZeroDimensionalSpace (sp34)) :=
  have _h5385 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic13 _ _ fact2558 («conditional_rule.open-extension-scattered» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(DiscreteTopology (sp34)) :=
  have _h5390 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  have _h5393 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  have _h5396 : Nonempty (sp59) := condition2711
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (sp59)))

private theorem fact2738 : TopologyByExample.CountablyParacompactSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic3 _ _ fact2738 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : CompactSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ParacompactSpace (sp34) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : T0Space (sp63) :=
  propLogic26 _ _ Shared01.fact1119 («conditional_rule.open-extension-t0» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(T1Space (sp63)) :=
  have _h5409 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(T2Space (sp63)) :=
  have _h5412 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(T25Space (sp63)) :=
  have _h5415 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  have _h5418 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : ¬(RegularSpace (sp63)) :=
  have _h5421 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(CompletelyRegularSpace (sp63)) :=
  have _h5424 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : NormalSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : CompletelyNormalSpace (sp63) :=
  propLogic26 _ _ Shared01.fact1090 («conditional_rule.open-extension-completely-normal» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : ¬(PerfectlyNormalSpace (sp63)) :=
  have _h5431 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : PreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : TopologyByExample.PathPreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : TopologyByExample.ArcConnectedSpace (sp63) :=
  propLogic56 _ _ _ Shared01.fact1080 Shared01.fact1121
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : LocallyConnectedSpace (sp63) :=
  propLogic26 _ _ Shared01.fact1109 («conditional_rule.open-extension-locally-connected» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : LocallyPathConnectedSpace (sp63) :=
  propLogic26 _ _ Shared01.fact1110 («conditional_rule.open-extension-locally-path-connected» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : TopologyByExample.LocallyArcConnectedSpace (sp63) :=
  propLogic58 _ _ _ Shared01.fact1081 fact2754
    («conditional_rule.open-extension-locally-arc-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic223 _ _ _ Shared01.fact1094 Shared01.fact1084
    («conditional_rule.open-extension-biconnected-reflection» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic62 _ _ Shared01.fact1120 («conditional_rule.open-extension-dispersion-point» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : TopologyByExample.StronglyConnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  have _h5452 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(TotallyDisconnectedSpace (sp63)) :=
  have _h5455 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TotallySeparatedSpace (sp63)) :=
  have _h5458 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h5461 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic23 _ _ Shared01.fact1115 («conditional_rule.open-extension-scattered» (X :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(DiscreteTopology (sp63)) :=
  have _h5466 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  have _h5469 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  have _h5472 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (unitInterval)))

private theorem fact2769 : TopologyByExample.CountablyParacompactSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic3 _ _ fact2769 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : CompactSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ParacompactSpace (sp63) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : T0Space (sp2) :=
  propLogic113 _ _ _ _ _ fact2076 fact895 Shared02.fact1182 fact896 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : T1Space (sp2) :=
  propLogic113 _ _ _ _ _ fact2076 fact895 Shared02.fact1181 fact898 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ¬(T2Space (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact900 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : ¬(T25Space (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact902 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic173 _ _ _ _ _ fact2076 fact895 fact904 («conditional_rule.wedge-functionally-hausdorff»
    (X := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : ¬(RegularSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2160 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic173 _ _ _ _ _ fact2076 fact895 fact2165 («conditional_rule.wedge-completely-regular» (X
    := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : ¬(NormalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2168 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2781 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic173 _ _ _ _ _ fact2076 fact895 fact2170 («conditional_rule.wedge-completely-normal» (X
    := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2172 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : ¬(PreconnectedSpace (sp2)) :=
  propLogic111 _ _ _ _ _ fact2076 fact895 fact1715 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(TopologyByExample.PathPreconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact917 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic173 _ _ _ _ _ fact2076 fact895 fact919 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : ¬(LocallyConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact914 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact922 («conditional_rule.wedge-locally-path-connected»
    (X := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact924 («conditional_rule.wedge-locally-arc-connected»
    (X := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic0 _ _ fact2783 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact2789 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ fact2076 fact895 fact1725 («conditional_rule.wedge-strongly-connected» (X
    := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : TopologyByExample.TotallyPathDisconnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ fact2076 fact895 Shared02.fact1184 fact913
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.TwoLimitSequence))
    (Y := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

private theorem fact2793 : ¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic9 _ _ _ fact911 fact915 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2793 («conditional_rule.wedge-totally-disconnected»
    (X := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

private theorem fact2795 : ¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic1 _ _ fact900 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2795 («conditional_rule.wedge-totally-separated» (X
    := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

private theorem fact2797 : ¬(ZeroDimensionalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic1 _ _ fact2165 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2797 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

private theorem fact2799 : ¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic8 _ _ _ fact898 fact2793 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2799 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ¬(DiscreteTopology (sp2)) :=
  propLogic173 _ _ _ _ _ fact2076 fact895 fact915 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

private theorem fact2802 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic0 _ _ fact900 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2803 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic112 _ _ _ _ _ fact2076 fact895 fact2802 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

private theorem fact2804 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))) :=
  propLogic0 _ _ fact2802 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic173 _ _ _ _ _ fact2076 fact895 fact2804 («conditional_rule.wedge-completely-metrizable»
    (X := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : TopologyByExample.CountablyMetacompactSpace (sp2) :=
  propLogic109 _ _ _ _ _ fact2076 fact895 fact859 fact937
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.TwoLimitSequence)) (Y
    := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : CompactSpace (sp2) :=
  propLogic109 _ _ _ _ _ fact2076 fact895 fact856 fact2157 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ParacompactSpace (sp2) :=
  propLogic113 _ _ _ _ _ fact2076 fact895 fact2044 fact2193 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : ¬(PreconnectedSpace (sp66)) :=
  propLogic13 _ _ fact1715 («conditional_rule.countable-power-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  propLogic13 _ _ fact1718 («conditional_rule.countable-power-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact2810 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact2809 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact2812 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2814 : ParacompactSpace (sp66) :=
  propLogic4 _ _ fact1742 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.TwoLimitSequence) :=
  propLogic0 _ _ fact1715 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.TwoLimitSequence) :=
  propLogic1 _ _ fact2815 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : T0Space (sp55) :=
  propLogic178 _ _ Shared01.fact727 Shared01.fact727 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : T1Space (sp55) :=
  propLogic178 _ _ Shared03.fact371 Shared03.fact371 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2819 : T2Space (sp55) :=
  propLogic178 _ _ Shared03.fact370 Shared03.fact370 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : T25Space (sp55) :=
  propLogic178 _ _ Shared00.fact1066 Shared00.fact1066 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : TopologyByExample.FunctionallyHausdorffSpace (sp55) :=
  propLogic178 _ _ Shared00.fact1052 Shared00.fact1052
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : RegularSpace (sp55) :=
  propLogic178 _ _ Shared03.fact377 Shared03.fact377 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : CompletelyRegularSpace (sp55) :=
  propLogic178 _ _ Shared03.fact380 Shared03.fact380 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : NormalSpace (sp55) :=
  propLogic178 _ _ Shared03.fact392 Shared03.fact392 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : CompletelyNormalSpace (sp55) :=
  propLogic178 _ _ Shared03.fact375 Shared03.fact375 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : PerfectlyNormalSpace (sp55) :=
  propLogic178 _ _ Shared03.fact374 Shared03.fact374 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : ¬(PreconnectedSpace (sp55)) :=
  have _h5591 : Nonempty TopologyByExample.WarsawCircle := condition874
  have _h5592 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h5595 : Nonempty TopologyByExample.WarsawCircle := condition874
  have _h5596 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.WarsawCircle))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact2828 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : ¬(LocallyConnectedSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact390 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic179 _ _ Shared02.fact896 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact1056 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2833 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact2827 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact707 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2835 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic12 _ _ _ fact2818 fact2834 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h5613 : Nonempty TopologyByExample.WarsawCircle := condition874
  have _h5614 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared01.fact720 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact1064 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact1067 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact1059 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : ¬(DiscreteTopology (sp55)) :=
  propLogic179 _ _ Shared01.fact719 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2842 : TopologicalSpace.MetrizableSpace (sp55) :=
  propLogic178 _ _ Shared03.fact369 Shared03.fact369 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : TopologicalSpace.IsCompletelyMetrizableSpace (sp55) :=
  propLogic178 _ _ Shared03.fact368 Shared03.fact368 («conditional_rule.sum-completely-metrizable»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic178 _ _ Shared03.fact387 Shared03.fact387 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : CompactSpace (sp55) :=
  propLogic178 _ _ Shared03.fact378 Shared03.fact378 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2846 : ParacompactSpace (sp55) :=
  propLogic178 _ _ Shared03.fact394 Shared03.fact394 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2847 : T0Space (sp67) :=
  propLogic178 _ _ Shared01.fact1119 Shared01.fact1119 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2848 : T1Space (sp67) :=
  propLogic178 _ _ Shared01.fact1105 Shared01.fact1105 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2849 : T2Space (sp67) :=
  propLogic178 _ _ Shared01.fact1104 Shared01.fact1104 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2850 : T25Space (sp67) :=
  propLogic178 _ _ Shared01.fact1123 Shared01.fact1123 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2851 : TopologyByExample.FunctionallyHausdorffSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1103 Shared01.fact1103
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : RegularSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1091 Shared01.fact1091 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : CompletelyRegularSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1092 Shared01.fact1092 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : NormalSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1111 Shared01.fact1111 («conditional_rule.sum-normal» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2855 : CompletelyNormalSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1090 Shared01.fact1090 («conditional_rule.sum-completely-normal» (X
    := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : PerfectlyNormalSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1096 Shared01.fact1096 («conditional_rule.sum-perfectly-normal» (X
    := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2857 : ¬(PreconnectedSpace (sp67)) :=
  have _h5657 : Nonempty unitInterval := condition1220
  have _h5658 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2858 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  have _h5661 : Nonempty unitInterval := condition1220
  have _h5662 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2859 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact2858 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : LocallyConnectedSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1109 Shared01.fact1109 («conditional_rule.sum-locally-connected» (X
    := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : LocallyPathConnectedSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1110 Shared01.fact1110
    («conditional_rule.sum-locally-path-connected» (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : TopologyByExample.LocallyArcConnectedSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1081 Shared01.fact1081
    («conditional_rule.sum-locally-arc-connected» (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic0 _ _ fact2857 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic179 _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic12 _ _ _ fact2848 fact2864 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  have _h5679 : Nonempty unitInterval := condition1220
  have _h5680 : Nonempty unitInterval := condition1220
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2867 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic179 _ _ Shared01.fact1120 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic179 _ _ Shared01.fact1122 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic179 _ _ Shared01.fact1124 («conditional_rule.sum-zero-dimensional» (X := (unitInterval))
    (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic179 _ _ Shared01.fact1115 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : ¬(DiscreteTopology (sp67)) :=
  propLogic179 _ _ Shared01.fact1083 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2872 : TopologicalSpace.MetrizableSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1086 Shared01.fact1086 («conditional_rule.sum-metrizable» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2873 : TopologicalSpace.IsCompletelyMetrizableSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1088 Shared01.fact1088
    («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2874 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1098 Shared01.fact1098
    («conditional_rule.sum-countably-metacompact» (X := (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : CompactSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1085 Shared01.fact1085 («conditional_rule.sum-compact» (X :=
    (unitInterval)) (Y := (unitInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2876 : ParacompactSpace (sp67) :=
  propLogic178 _ _ Shared01.fact1112 Shared01.fact1112 («conditional_rule.sum-paracompact» (X :=
    (unitInterval)) (Y := (unitInterval)))
-- 110000000000000000000000000000: sum(radial-plane, two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness2 : (T0Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (T1Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(RegularSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ParacompactSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.TwoLimitSequence)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6,
    fact7, fact8, fact9, fact12, fact13, fact14, fact18, fact20, fact22, fact23, fact25, fact26,
    fact24, fact27, fact28, fact29, fact30, fact31, fact32, fact33, fact34, fact35, fact36⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises2 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)) = (fun i ↦ (3 : Nat).testBit i.val) :=
  Core.mk_realises 3 (dec_true fact0) (dec_true fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_false fact12) (dec_false fact13) (dec_false fact14) (dec_false fact18)
    (dec_false fact20) (dec_false fact22) (dec_false fact23) (dec_false fact25) (dec_false fact26)
    (dec_false fact24) (dec_false fact27) (dec_false fact28) (dec_false fact29) (dec_false fact30)
    (dec_false fact31) (dec_false fact32) (dec_false fact33) (dec_false fact34) (dec_false fact35)
    (dec_false fact36)

/-- Existence of the indicated topological profile. -/
theorem existsRow2 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.TwoLimitSequence)), inferInstance,
    realises2⟩
-- 000000000010000000000000000000: indiscrete-loop-blowup(
--   ultrafilter-attachment-punctured-fan-naturals-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness19 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)))) :=
    ⟨fact40, fact41, fact42, fact43, fact44, fact49, fact51, fact54, fact56, fact60, fact63,
    fact66, fact68, fact70, fact72, fact73, fact74, fact75, fact76, fact77, fact78, fact79, fact80,
    fact81, fact82, fact83, fact84, fact85, fact88, fact90⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises19 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)) = (fun i ↦ (1024 : Nat).testBit i.val) :=
  Core.mk_realises 1024 (dec_false fact40) (dec_false fact41) (dec_false fact42) (dec_false fact43)
    (dec_false fact44) (dec_false fact49) (dec_false fact51) (dec_false fact54) (dec_false fact56)
    (dec_false fact60) (dec_true fact63) (dec_false fact66) (dec_false fact68) (dec_false fact70)
    (dec_false fact72) (dec_false fact73) (dec_false fact74) (dec_false fact75) (dec_false fact76)
    (dec_false fact77) (dec_false fact78) (dec_false fact79) (dec_false fact80) (dec_false fact81)
    (dec_false fact82) (dec_false fact83) (dec_false fact84) (dec_false fact85) (dec_false fact88)
    (dec_false fact90)

/-- Existence of the indicated topological profile. -/
theorem existsRow19 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1024 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterCap.fanPower)),
    inferInstance, realises19⟩
-- 000000000011000000000000000000: indiscrete-tail-blowup( uniform-cone(
--   ultrafilter-attachment-punctured-fan-naturals-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness38 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) := ⟨fact92, fact93, fact97, fact98, fact99,
    fact101, fact103, fact105, fact107, fact109, fact111, fact95, fact96, fact113, fact115,
    fact116, fact117, fact118, fact119, fact120, fact121, fact122, fact123, fact124, fact127,
    fact128, fact129, fact131, fact133, fact135⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises38 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))) = (fun i ↦ (3072 :
    Nat).testBit i.val) :=
  Core.mk_realises 3072 (dec_false fact92) (dec_false fact93) (dec_false fact97) (dec_false fact98)
    (dec_false fact99) (dec_false fact101) (dec_false fact103) (dec_false fact105) (dec_false
    fact107) (dec_false fact109) (dec_true fact111) (dec_true fact95) (dec_false fact96) (dec_false
    fact113) (dec_false fact115) (dec_false fact116) (dec_false fact117) (dec_false fact118)
    (dec_false fact119) (dec_false fact120) (dec_false fact121) (dec_false fact122) (dec_false
    fact123) (dec_false fact124) (dec_false fact127) (dec_false fact128) (dec_false fact129)
    (dec_false fact131) (dec_false fact133) (dec_false fact135)

/-- Existence of the indicated topological profile. -/
theorem existsRow38 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3072 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))), inferInstance, realises38⟩
-- 000000000011100000000000000000: indiscrete-loop-blowup( uniform-cone(
--   ultrafilter-attachment-punctured-fan-naturals-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness49 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))))) := ⟨fact136, fact137, fact138, fact139,
    fact140, fact141, fact142, fact143, fact144, fact145, fact146, fact147, fact149, fact150,
    fact151, fact152, fact153, fact154, fact155, fact156, fact157, fact158, fact159, fact160,
    fact162, fact163, fact164, fact165, fact166, fact167⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises49 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))) = (fun i ↦ (7168 :
    Nat).testBit i.val) :=
  Core.mk_realises 7168 (dec_false fact136) (dec_false fact137) (dec_false fact138) (dec_false
    fact139) (dec_false fact140) (dec_false fact141) (dec_false fact142) (dec_false fact143)
    (dec_false fact144) (dec_false fact145) (dec_true fact146) (dec_true fact147) (dec_true
    fact149) (dec_false fact150) (dec_false fact151) (dec_false fact152) (dec_false fact153)
    (dec_false fact154) (dec_false fact155) (dec_false fact156) (dec_false fact157) (dec_false
    fact158) (dec_false fact159) (dec_false fact160) (dec_false fact162) (dec_false fact163)
    (dec_false fact164) (dec_false fact165) (dec_false fact166) (dec_false fact167)

/-- Existence of the indicated topological profile. -/
theorem existsRow49 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7168 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))), inferInstance, realises49⟩
-- 110000000011100000000000000000: uniform-cone(ultrafilter-attachment-punctured-fan-naturals-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness51 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)))) := ⟨fact168, fact169, fact170, fact171, fact173,
    fact100, fact102, fact104, fact106, fact108, fact110, fact94, fact148, fact112, fact114,
    fact174, fact175, fact176, fact177, fact179, fact183, fact184, fact185, fact186, fact182,
    fact181, fact188, fact130, fact132, fact134⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises51 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)) = (fun i ↦ (7171 : Nat).testBit i.val) :=
  Core.mk_realises 7171 (dec_true fact168) (dec_true fact169) (dec_false fact170) (dec_false
    fact171) (dec_false fact173) (dec_false fact100) (dec_false fact102) (dec_false fact104)
    (dec_false fact106) (dec_false fact108) (dec_true fact110) (dec_true fact94) (dec_true fact148)
    (dec_false fact112) (dec_false fact114) (dec_false fact174) (dec_false fact175) (dec_false
    fact176) (dec_false fact177) (dec_false fact179) (dec_false fact183) (dec_false fact184)
    (dec_false fact185) (dec_false fact186) (dec_false fact182) (dec_false fact181) (dec_false
    fact188) (dec_false fact130) (dec_false fact132) (dec_false fact134)

/-- Existence of the indicated topological profile. -/
theorem existsRow51 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7171 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower)), inferInstance,
    realises51⟩
-- 000000000010010000000000000000: indiscrete-loop-blowup(ultrafilter-rudin-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness87 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)))) := ⟨fact192, fact193, fact194, fact195, fact196,
    fact203, fact207, fact214, fact216, fact218, fact221, fact224, fact226, fact228, fact230,
    fact231, fact232, fact233, fact234, fact235, fact236, fact237, fact238, fact239, fact240,
    fact241, fact242, fact243, fact245, fact247⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises87 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)) = (fun i ↦ (9216 : Nat).testBit i.val) :=
  Core.mk_realises 9216 (dec_false fact192) (dec_false fact193) (dec_false fact194) (dec_false
    fact195) (dec_false fact196) (dec_false fact203) (dec_false fact207) (dec_false fact214)
    (dec_false fact216) (dec_false fact218) (dec_true fact221) (dec_false fact224) (dec_false
    fact226) (dec_true fact228) (dec_false fact230) (dec_false fact231) (dec_false fact232)
    (dec_false fact233) (dec_false fact234) (dec_false fact235) (dec_false fact236) (dec_false
    fact237) (dec_false fact238) (dec_false fact239) (dec_false fact240) (dec_false fact241)
    (dec_false fact242) (dec_false fact243) (dec_false fact245) (dec_false fact247)

/-- Existence of the indicated topological profile. -/
theorem existsRow87 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9216 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UltrafilterRudinDowker)),
    inferInstance, realises87⟩
-- 110000000011110000000000000000: uniform-cone(ultrafilter-rudin-dowker)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness119 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)))) := ⟨fact248,
    fact249, fact251, fact253, fact254, fact255, fact256, fact257, fact258, fact259, fact261,
    fact260, fact262, fact263, fact264, fact265, fact266, fact267, fact268, fact270, fact274,
    fact275, fact276, fact277, fact273, fact272, fact280, fact281, fact282, fact283⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises119 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)) = (fun i ↦ (15363 : Nat).testBit i.val) :=
  Core.mk_realises 15363 (dec_true fact248) (dec_true fact249) (dec_false fact251) (dec_false
    fact253) (dec_false fact254) (dec_false fact255) (dec_false fact256) (dec_false fact257)
    (dec_false fact258) (dec_false fact259) (dec_true fact261) (dec_true fact260) (dec_true
    fact262) (dec_true fact263) (dec_false fact264) (dec_false fact265) (dec_false fact266)
    (dec_false fact267) (dec_false fact268) (dec_false fact270) (dec_false fact274) (dec_false
    fact275) (dec_false fact276) (dec_false fact277) (dec_false fact273) (dec_false fact272)
    (dec_false fact280) (dec_false fact281) (dec_false fact282) (dec_false fact283)

/-- Existence of the indicated topological profile. -/
theorem existsRow119 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15363
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.UltrafilterRudinDowker)), inferInstance,
    realises119⟩
-- 110000000000000000010000000000: sum( ultrafilter-attachment-punctured-fan-naturals-power,
--   ultrafilter-attachment-punctured-fan-naturals-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness297 : (T0Space ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (T1Space
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower))) ∧
    (¬(T2Space ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(T25Space
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(RegularSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(NormalSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompactSpace ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower))))
    := ⟨fact284, fact285, fact286, fact287, fact288, fact289, fact290, fact291, fact292, fact293,
    fact294, fact295, fact296, fact297, fact298, fact300, fact301, fact302, fact303, fact305,
    fact309, fact311, fact313, fact315, fact317, fact318, fact319, fact320, fact321, fact322⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises297 : Core.studyRow ((TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)) = (fun i ↦ (524291 : Nat).testBit i.val) :=
  Core.mk_realises 524291 (dec_true fact284) (dec_true fact285) (dec_false fact286) (dec_false
    fact287) (dec_false fact288) (dec_false fact289) (dec_false fact290) (dec_false fact291)
    (dec_false fact292) (dec_false fact293) (dec_false fact294) (dec_false fact295) (dec_false
    fact296) (dec_false fact297) (dec_false fact298) (dec_false fact300) (dec_false fact301)
    (dec_false fact302) (dec_false fact303) (dec_true fact305) (dec_false fact309) (dec_false
    fact311) (dec_false fact313) (dec_false fact315) (dec_false fact317) (dec_false fact318)
    (dec_false fact319) (dec_false fact320) (dec_false fact321) (dec_false fact322)

/-- Existence of the indicated topological profile. -/
theorem existsRow297 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524291
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.UltrafilterCap.fanPower) ⊕ (TopologyByExample.UltrafilterCap.fanPower)),
    inferInstance, realises297⟩
-- 110000000010000000010000000000: wedge( ultrafilter-attachment-punctured-fan-naturals-power,
--   ultrafilter-attachment-punctured-fan-naturals-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness306 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)))) := ⟨fact323, fact324, fact325, fact326, fact327,
    fact328, fact329, fact330, fact331, fact332, fact333, fact334, fact335, fact336, fact337,
    fact338, fact340, fact341, fact342, fact343, fact344, fact345, fact346, fact347, fact348,
    fact349, fact350, fact351, fact352, fact353⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises306 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)) = (fun
    i ↦ (525315 : Nat).testBit i.val) :=
  Core.mk_realises 525315 (dec_true fact323) (dec_true fact324) (dec_false fact325) (dec_false
    fact326) (dec_false fact327) (dec_false fact328) (dec_false fact329) (dec_false fact330)
    (dec_false fact331) (dec_false fact332) (dec_true fact333) (dec_false fact334) (dec_false
    fact335) (dec_false fact336) (dec_false fact337) (dec_false fact338) (dec_false fact340)
    (dec_false fact341) (dec_false fact342) (dec_true fact343) (dec_false fact344) (dec_false
    fact345) (dec_false fact346) (dec_false fact347) (dec_false fact348) (dec_false fact349)
    (dec_false fact350) (dec_false fact351) (dec_false fact352) (dec_false fact353)

/-- Existence of the indicated topological profile. -/
theorem existsRow306 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525315
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPower)
    (TopologyByExample.UltrafilterCap.fanPower)), inferInstance, realises306⟩
-- 110000000010000010010000000000: ultrafilter-attachment-punctured-fan-naturals-power

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness333 : (T0Space TopologyByExample.UltrafilterCap.fanPower) ∧ (T1Space
    TopologyByExample.UltrafilterCap.fanPower) ∧ (¬(T2Space
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(T25Space
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCap.fanPower)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCap.fanPower)) := ⟨fact45, fact37, fact46, fact47, fact172,
    fact48, fact50, fact53, fact55, fact59, fact62, fact65, fact67, fact69, fact71, fact299,
    fact61, fact306, fact64, fact304, fact308, fact310, fact312, fact314, fact316, fact180,
    fact187, fact57, fact87, fact89⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises333 : Core.studyRow (TopologyByExample.UltrafilterCap.fanPower) = (fun i ↦ (590851
    : Nat).testBit i.val) :=
  Core.mk_realises 590851 (dec_true fact45) (dec_true fact37) (dec_false fact46) (dec_false fact47)
    (dec_false fact172) (dec_false fact48) (dec_false fact50) (dec_false fact53) (dec_false fact55)
    (dec_false fact59) (dec_true fact62) (dec_false fact65) (dec_false fact67) (dec_false fact69)
    (dec_false fact71) (dec_false fact299) (dec_true fact61) (dec_false fact306) (dec_false fact64)
    (dec_true fact304) (dec_false fact308) (dec_false fact310) (dec_false fact312) (dec_false
    fact314) (dec_false fact316) (dec_false fact180) (dec_false fact187) (dec_false fact57)
    (dec_false fact87) (dec_false fact89)

/-- Existence of the indicated topological profile. -/
theorem existsRow333 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590851
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCap.fanPower), inferInstance, realises333⟩
-- 111000000010000010010000000000: swingle-arens-local

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness334 : (T0Space TopologyByExample.SwingleArensLocal) ∧ (T1Space
    TopologyByExample.SwingleArensLocal) ∧ (T2Space TopologyByExample.SwingleArensLocal) ∧
    (¬(T25Space TopologyByExample.SwingleArensLocal)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.SwingleArensLocal)) ∧
    (¬(RegularSpace TopologyByExample.SwingleArensLocal)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(NormalSpace TopologyByExample.SwingleArensLocal)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.SwingleArensLocal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SwingleArensLocal)) ∧ (PreconnectedSpace TopologyByExample.SwingleArensLocal)
    ∧ (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.SwingleArensLocal)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.SwingleArensLocal)) ∧
    (¬(LocallyConnectedSpace TopologyByExample.SwingleArensLocal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleArensLocal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.SwingleArensLocal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleArensLocal)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleArensLocal) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(DiscreteTopology
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleArensLocal)) ∧ (¬(CompactSpace TopologyByExample.SwingleArensLocal)) ∧
    (¬(ParacompactSpace TopologyByExample.SwingleArensLocal)) := ⟨fact356, fact355, fact354,
    fact357, fact358, fact359, fact360, fact362, fact363, fact366, fact368, fact370, fact371,
    fact372, fact373, fact374, fact367, fact375, fact369, fact376, fact379, fact380, fact381,
    fact382, fact383, fact384, fact385, fact364, fact386, fact387⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises334 : Core.studyRow (TopologyByExample.SwingleArensLocal) = (fun i ↦ (590855 :
    Nat).testBit i.val) :=
  Core.mk_realises 590855 (dec_true fact356) (dec_true fact355) (dec_true fact354) (dec_false
    fact357) (dec_false fact358) (dec_false fact359) (dec_false fact360) (dec_false fact362)
    (dec_false fact363) (dec_false fact366) (dec_true fact368) (dec_false fact370) (dec_false
    fact371) (dec_false fact372) (dec_false fact373) (dec_false fact374) (dec_true fact367)
    (dec_false fact375) (dec_false fact369) (dec_true fact376) (dec_false fact379) (dec_false
    fact380) (dec_false fact381) (dec_false fact382) (dec_false fact383) (dec_false fact384)
    (dec_false fact385) (dec_false fact364) (dec_false fact386) (dec_false fact387)

/-- Existence of the indicated topological profile. -/
theorem existsRow334 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590855
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SwingleArensLocal), inferInstance, realises334⟩
-- 111100000010000010010000000000: swingle-scott-local

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness335 : (T0Space TopologyByExample.SwingleScottLocal) ∧ (T1Space
    TopologyByExample.SwingleScottLocal) ∧ (T2Space TopologyByExample.SwingleScottLocal) ∧
    (T25Space TopologyByExample.SwingleScottLocal) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.SwingleScottLocal)) ∧
    (¬(RegularSpace TopologyByExample.SwingleScottLocal)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(NormalSpace TopologyByExample.SwingleScottLocal)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.SwingleScottLocal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SwingleScottLocal)) ∧ (PreconnectedSpace TopologyByExample.SwingleScottLocal)
    ∧ (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.SwingleScottLocal)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.SwingleScottLocal)) ∧
    (¬(LocallyConnectedSpace TopologyByExample.SwingleScottLocal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleScottLocal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.SwingleScottLocal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleScottLocal)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleScottLocal) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(DiscreteTopology
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleScottLocal)) ∧ (¬(CompactSpace TopologyByExample.SwingleScottLocal)) ∧
    (¬(ParacompactSpace TopologyByExample.SwingleScottLocal)) := ⟨fact391, fact390, fact389,
    fact388, fact392, fact393, fact394, fact396, fact397, fact400, fact402, fact404, fact405,
    fact406, fact407, fact408, fact401, fact409, fact403, fact410, fact413, fact414, fact415,
    fact416, fact418, fact417, fact419, fact398, fact420, fact421⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises335 : Core.studyRow (TopologyByExample.SwingleScottLocal) = (fun i ↦ (590863 :
    Nat).testBit i.val) :=
  Core.mk_realises 590863 (dec_true fact391) (dec_true fact390) (dec_true fact389) (dec_true
    fact388) (dec_false fact392) (dec_false fact393) (dec_false fact394) (dec_false fact396)
    (dec_false fact397) (dec_false fact400) (dec_true fact402) (dec_false fact404) (dec_false
    fact405) (dec_false fact406) (dec_false fact407) (dec_false fact408) (dec_true fact401)
    (dec_false fact409) (dec_false fact403) (dec_true fact410) (dec_false fact413) (dec_false
    fact414) (dec_false fact415) (dec_false fact416) (dec_false fact418) (dec_false fact417)
    (dec_false fact419) (dec_false fact398) (dec_false fact420) (dec_false fact421)

/-- Existence of the indicated topological profile. -/
theorem existsRow335 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590863
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SwingleScottLocal), inferInstance, realises335⟩
-- 111110000010000010010000000000: swingle-power-local

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness336 : (T0Space TopologyByExample.SwinglePowerLocal) ∧ (T1Space
    TopologyByExample.SwinglePowerLocal) ∧ (T2Space TopologyByExample.SwinglePowerLocal) ∧
    (T25Space TopologyByExample.SwinglePowerLocal) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwinglePowerLocal) ∧ (¬(RegularSpace TopologyByExample.SwinglePowerLocal)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.SwinglePowerLocal)) ∧ (¬(NormalSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (PreconnectedSpace TopologyByExample.SwinglePowerLocal)
    ∧ (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.SwinglePowerLocal)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.SwinglePowerLocal)) ∧
    (¬(LocallyConnectedSpace TopologyByExample.SwinglePowerLocal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.SwinglePowerLocal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwinglePowerLocal) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(DiscreteTopology
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwinglePowerLocal)) ∧ (¬(CompactSpace TopologyByExample.SwinglePowerLocal)) ∧
    (¬(ParacompactSpace TopologyByExample.SwinglePowerLocal)) := ⟨fact426, fact425, fact424,
    fact423, fact422, fact427, fact428, fact430, fact431, fact434, fact436, fact441, fact440,
    fact443, fact444, fact447, fact435, fact437, fact442, fact448, fact449, fact450, fact451,
    fact452, fact446, fact445, fact453, fact432, fact455, fact456⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises336 : Core.studyRow (TopologyByExample.SwinglePowerLocal) = (fun i ↦ (590879 :
    Nat).testBit i.val) :=
  Core.mk_realises 590879 (dec_true fact426) (dec_true fact425) (dec_true fact424) (dec_true
    fact423) (dec_true fact422) (dec_false fact427) (dec_false fact428) (dec_false fact430)
    (dec_false fact431) (dec_false fact434) (dec_true fact436) (dec_false fact441) (dec_false
    fact440) (dec_false fact443) (dec_false fact444) (dec_false fact447) (dec_true fact435)
    (dec_false fact437) (dec_false fact442) (dec_true fact448) (dec_false fact449) (dec_false
    fact450) (dec_false fact451) (dec_false fact452) (dec_false fact446) (dec_false fact445)
    (dec_false fact453) (dec_false fact432) (dec_false fact455) (dec_false fact456)

/-- Existence of the indicated topological profile. -/
theorem existsRow336 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (590879
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SwinglePowerLocal), inferInstance, realises336⟩
-- 110000000010000010110000000000: ultrafilter-doubled-rudin-rationals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness359 : (T0Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) ∧ (T1Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) ∧
    (¬(T2Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(T25Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(RegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(CompletelyRegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(NormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(CompletelyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(PerfectlyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (PreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(LocallyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(LocallyPathConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (TopologyByExample.BiconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) ∧
    (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) ∧
    (¬(TotallyDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TotallySeparatedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(ZeroDimensionalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(DiscreteTopology
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(CompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) ∧
    (¬(ParacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) :=
    ⟨fact458, fact457, fact459, fact460, fact461, fact462, fact463, fact470, fact471, fact472,
    fact473, fact479, fact480, fact481, fact482, fact483, fact474, fact476, fact464, fact475,
    fact485, fact486, fact487, fact488, fact484, fact489, fact490, fact466, fact491, fact492⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises359 : Core.studyRow
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) = (fun i
    ↦ (852995 : Nat).testBit i.val) :=
  Core.mk_realises 852995 (dec_true fact458) (dec_true fact457) (dec_false fact459) (dec_false
    fact460) (dec_false fact461) (dec_false fact462) (dec_false fact463) (dec_false fact470)
    (dec_false fact471) (dec_false fact472) (dec_true fact473) (dec_false fact479) (dec_false
    fact480) (dec_false fact481) (dec_false fact482) (dec_false fact483) (dec_true fact474)
    (dec_false fact476) (dec_true fact464) (dec_true fact475) (dec_false fact485) (dec_false
    fact486) (dec_false fact487) (dec_false fact488) (dec_false fact484) (dec_false fact489)
    (dec_false fact490) (dec_false fact466) (dec_false fact491) (dec_false fact492)

/-- Existence of the indicated topological profile. -/
theorem existsRow359 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (852995
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals),
    inferInstance, realises359⟩
-- 111000000010000010110000000000: ultrafilter-corkscrew-tree-non-urysohn-rudin

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness360 : (T0Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) ∧
    (T1Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) ∧ (T2Space
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) ∧ (¬(T25Space
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (TopologyByExample.BiconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)
    ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin))
    ∧ (¬(DiscreteTopology TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) := ⟨fact495, fact494, fact493,
    fact496, fact497, fact498, fact499, fact506, fact507, fact508, fact509, fact513, fact512,
    fact514, fact515, fact516, fact510, fact517, fact500, fact518, fact519, fact520, fact521,
    fact522, fact524, fact525, fact526, fact502, fact527, fact528⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises360 : Core.studyRow (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) =
    (fun i ↦ (852999 : Nat).testBit i.val) :=
  Core.mk_realises 852999 (dec_true fact495) (dec_true fact494) (dec_true fact493) (dec_false
    fact496) (dec_false fact497) (dec_false fact498) (dec_false fact499) (dec_false fact506)
    (dec_false fact507) (dec_false fact508) (dec_true fact509) (dec_false fact513) (dec_false
    fact512) (dec_false fact514) (dec_false fact515) (dec_false fact516) (dec_true fact510)
    (dec_false fact517) (dec_true fact500) (dec_true fact518) (dec_false fact519) (dec_false
    fact520) (dec_false fact521) (dec_false fact522) (dec_false fact524) (dec_false fact525)
    (dec_false fact526) (dec_false fact502) (dec_false fact527) (dec_false fact528)

/-- Existence of the indicated topological profile. -/
theorem existsRow360 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (852999
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin), inferInstance, realises360⟩
-- 111100000010000010110000000000: ultrafilter-corkscrew-tree-irregular-lattice-rudin

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness361 : (T0Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧
    (T1Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧ (T2Space
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧ (T25Space
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧
    (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) := ⟨fact532, fact531,
    fact530, fact529, fact535, fact536, fact537, fact543, fact544, fact545, fact546, fact549,
    fact548, fact550, fact551, fact552, fact547, fact553, fact533, fact554, fact555, fact556,
    fact557, fact558, fact560, fact559, fact561, fact539, fact562, fact563⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises361 : Core.studyRow
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) = (fun i ↦ (853007 :
    Nat).testBit i.val) :=
  Core.mk_realises 853007 (dec_true fact532) (dec_true fact531) (dec_true fact530) (dec_true
    fact529) (dec_false fact535) (dec_false fact536) (dec_false fact537) (dec_false fact543)
    (dec_false fact544) (dec_false fact545) (dec_true fact546) (dec_false fact549) (dec_false
    fact548) (dec_false fact550) (dec_false fact551) (dec_false fact552) (dec_true fact547)
    (dec_false fact553) (dec_true fact533) (dec_true fact554) (dec_false fact555) (dec_false
    fact556) (dec_false fact557) (dec_false fact558) (dec_false fact560) (dec_false fact559)
    (dec_false fact561) (dec_false fact539) (dec_false fact562) (dec_false fact563)

/-- Existence of the indicated topological profile. -/
theorem existsRow361 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (853007
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin), inferInstance, realises361⟩
-- 111101000010000010110000000000: ultrafilter-corkscrew-tree-rudin

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness362 : (T0Space TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧ (T1Space
    TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧ (T2Space
    TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧ (T25Space
    TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeRudin))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin)) := ⟨fact565, fact564, fact568, fact567,
    fact571, fact566, fact572, fact574, fact575, fact578, fact579, fact582, fact583, fact586,
    fact587, fact589, fact580, fact590, fact569, fact581, fact591, fact592, fact593, fact594,
    fact588, fact595, fact596, fact576, fact598, fact599⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises362 : Core.studyRow (TopologyByExample.UltrafilterCorkscrewTreeRudin) = (fun i ↦
    (853039 : Nat).testBit i.val) :=
  Core.mk_realises 853039 (dec_true fact565) (dec_true fact564) (dec_true fact568) (dec_true
    fact567) (dec_false fact571) (dec_true fact566) (dec_false fact572) (dec_false fact574)
    (dec_false fact575) (dec_false fact578) (dec_true fact579) (dec_false fact582) (dec_false
    fact583) (dec_false fact586) (dec_false fact587) (dec_false fact589) (dec_true fact580)
    (dec_false fact590) (dec_true fact569) (dec_true fact581) (dec_false fact591) (dec_false
    fact592) (dec_false fact593) (dec_false fact594) (dec_false fact588) (dec_false fact595)
    (dec_false fact596) (dec_false fact576) (dec_false fact598) (dec_false fact599)

/-- Existence of the indicated topological profile. -/
theorem existsRow362 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (853039
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCorkscrewTreeRudin), inferInstance, realises362⟩
-- 110000000010010010110000000000: ultrafilter-rudin-dowker

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness363 : (T0Space TopologyByExample.UltrafilterRudinDowker) ∧ (T1Space
    TopologyByExample.UltrafilterRudinDowker) ∧ (¬(T2Space
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(T25Space
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterRudinDowker) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (LocallyConnectedSpace
    TopologyByExample.UltrafilterRudinDowker) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterRudinDowker) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterRudinDowker)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterRudinDowker) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterRudinDowker) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterRudinDowker)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterRudinDowker)) := ⟨fact198, fact189, fact250, fact252, fact205,
    fact202, fact206, fact213, fact215, fact217, fact220, fact223, fact225, fact227, fact229,
    fact600, fact219, fact199, fact204, fact222, fact601, fact602, fact603, fact604, fact278,
    fact271, fact279, fact209, fact244, fact246⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises363 : Core.studyRow (TopologyByExample.UltrafilterRudinDowker) = (fun i ↦ (861187
    : Nat).testBit i.val) :=
  Core.mk_realises 861187 (dec_true fact198) (dec_true fact189) (dec_false fact250) (dec_false
    fact252) (dec_false fact205) (dec_false fact202) (dec_false fact206) (dec_false fact213)
    (dec_false fact215) (dec_false fact217) (dec_true fact220) (dec_false fact223) (dec_false
    fact225) (dec_true fact227) (dec_false fact229) (dec_false fact600) (dec_true fact219)
    (dec_false fact199) (dec_true fact204) (dec_true fact222) (dec_false fact601) (dec_false
    fact602) (dec_false fact603) (dec_false fact604) (dec_false fact278) (dec_false fact271)
    (dec_false fact279) (dec_false fact209) (dec_false fact244) (dec_false fact246)

/-- Existence of the indicated topological profile. -/
theorem existsRow363 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (861187
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterRudinDowker), inferInstance, realises363⟩
-- 110000000000000000011000000000: sum(rudin-dowker-space, two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness368 : (T0Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (T1Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(RegularSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(NormalSpace ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(CompactSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)))) := ⟨fact605,
    fact606, fact607, fact608, fact609, fact610, fact611, fact614, fact615, fact616, fact618,
    fact619, fact620, fact621, fact622, fact623, fact624, fact625, fact626, fact627, fact628,
    fact629, fact631, fact632, fact633, fact634, fact635, fact636, fact637, fact638⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises368 : Core.studyRow ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)) = (fun i ↦ (1572867 : Nat).testBit i.val) :=
  Core.mk_realises 1572867 (dec_true fact605) (dec_true fact606) (dec_false fact607) (dec_false
    fact608) (dec_false fact609) (dec_false fact610) (dec_false fact611) (dec_false fact614)
    (dec_false fact615) (dec_false fact616) (dec_false fact618) (dec_false fact619) (dec_false
    fact620) (dec_false fact621) (dec_false fact622) (dec_false fact623) (dec_false fact624)
    (dec_false fact625) (dec_false fact626) (dec_true fact627) (dec_true fact628) (dec_false
    fact629) (dec_false fact631) (dec_false fact632) (dec_false fact633) (dec_false fact634)
    (dec_false fact635) (dec_false fact636) (dec_false fact637) (dec_false fact638)

/-- Existence of the indicated topological profile. -/
theorem existsRow368 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572867 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.TwoLimitSequence)), inferInstance,
    realises368⟩
-- 111101000000000000011000000000: sum(rudin-dowker-space, thomas-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness372 : (T0Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T1Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T2Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T25Space ((TopologyByExample.RudinDowker.Space)
    ⊕ (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (RegularSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) := ⟨fact641, fact645, fact648, fact649, fact651,
    fact652, fact654, fact659, fact660, fact661, fact663, fact664, fact665, fact666, fact667,
    fact668, fact669, fact670, fact671, fact674, fact675, fact677, fact679, fact680, fact681,
    fact682, fact683, fact684, fact685, fact686⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises372 : Core.studyRow ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) = (fun i ↦ (1572911 : Nat).testBit i.val) :=
  Core.mk_realises 1572911 (dec_true fact641) (dec_true fact645) (dec_true fact648) (dec_true
    fact649) (dec_false fact651) (dec_true fact652) (dec_false fact654) (dec_false fact659)
    (dec_false fact660) (dec_false fact661) (dec_false fact663) (dec_false fact664) (dec_false
    fact665) (dec_false fact666) (dec_false fact667) (dec_false fact668) (dec_false fact669)
    (dec_false fact670) (dec_false fact671) (dec_true fact674) (dec_true fact675) (dec_false
    fact677) (dec_false fact679) (dec_false fact680) (dec_false fact681) (dec_false fact682)
    (dec_false fact683) (dec_false fact684) (dec_false fact685) (dec_false fact686)

/-- Existence of the indicated topological profile. -/
theorem existsRow372 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572911 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ThomasCorkscrew.Space)),
    inferInstance, realises372⟩
-- 111100000000000000011001000000: sum(sum(irregular-lattice, thomas-corkscrew), solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness412 : (T0Space (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered))) ∧ (T1Space
    (((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T2Space (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered))) ∧ (T25Space
    (((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(RegularSpace
    (((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyRegularSpace
    (((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(NormalSpace (((TopologyByExample.IrregularLattice)
    ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(CompletelyNormalSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(PerfectlyNormalSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(PreconnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(LocallyConnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(LocallyPathConnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (TotallyDisconnectedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (¬(TotallySeparatedSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(ZeroDimensionalSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.ScatteredSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (¬(DiscreteTopology (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(CompactSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(ParacompactSpace (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)))) :=
    ⟨fact688, fact690, fact692, fact694, fact696, fact698, fact700, fact701, fact702, fact703,
    fact707, fact708, fact709, fact710, fact711, fact712, fact713, fact714, fact715, fact717,
    fact719, fact721, fact722, fact724, fact725, fact726, fact727, fact728, fact729, fact730⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises412 : Core.studyRow (((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)) = (fun i ↦
    (9961487 : Nat).testBit i.val) :=
  Core.mk_realises 9961487 (dec_true fact688) (dec_true fact690) (dec_true fact692) (dec_true
    fact694) (dec_false fact696) (dec_false fact698) (dec_false fact700) (dec_false fact701)
    (dec_false fact702) (dec_false fact703) (dec_false fact707) (dec_false fact708) (dec_false
    fact709) (dec_false fact710) (dec_false fact711) (dec_false fact712) (dec_false fact713)
    (dec_false fact714) (dec_false fact715) (dec_true fact717) (dec_true fact719) (dec_false
    fact721) (dec_false fact722) (dec_true fact724) (dec_false fact725) (dec_false fact726)
    (dec_false fact727) (dec_false fact728) (dec_false fact729) (dec_false fact730)

/-- Existence of the indicated topological profile. -/
theorem existsRow412 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961487 : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) ⊕
    (TopologyByExample.SolomonScattered)), inferInstance, realises412⟩
-- 111101000000000000011001000000: sum(sum(thomas-corkscrew, omega-one), solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness414 : (T0Space (((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) ⊕ (TopologyByExample.SolomonScattered))) ∧ (T1Space
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T2Space (((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) ⊕ (TopologyByExample.SolomonScattered))) ∧ (T25Space
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (RegularSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(CompletelyRegularSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(NormalSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyNormalSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(PerfectlyNormalSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(PreconnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyConnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyPathConnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (TotallyDisconnectedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(TotallySeparatedSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ZeroDimensionalSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (TopologyByExample.ScatteredSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(DiscreteTopology
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompactSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ParacompactSpace
    (((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)))) := ⟨fact732, fact734, fact736, fact738, fact740,
    fact742, fact744, fact745, fact746, fact747, fact749, fact750, fact751, fact752, fact753,
    fact754, fact755, fact756, fact757, fact759, fact761, fact763, fact764, fact766, fact767,
    fact768, fact769, fact770, fact771, fact772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises414 : Core.studyRow (((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) ⊕ (TopologyByExample.SolomonScattered)) = (fun i ↦ (9961519 :
    Nat).testBit i.val) :=
  Core.mk_realises 9961519 (dec_true fact732) (dec_true fact734) (dec_true fact736) (dec_true
    fact738) (dec_false fact740) (dec_true fact742) (dec_false fact744) (dec_false fact745)
    (dec_false fact746) (dec_false fact747) (dec_false fact749) (dec_false fact750) (dec_false
    fact751) (dec_false fact752) (dec_false fact753) (dec_false fact754) (dec_false fact755)
    (dec_false fact756) (dec_false fact757) (dec_true fact759) (dec_true fact761) (dec_false
    fact763) (dec_false fact764) (dec_true fact766) (dec_false fact767) (dec_false fact768)
    (dec_false fact769) (dec_false fact770) (dec_false fact771) (dec_false fact772)

/-- Existence of the indicated topological profile. -/
theorem existsRow414 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961519 : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) ⊕
    (TopologyByExample.SolomonScattered)), inferInstance, realises414⟩
-- 111111110000000000011101000000: sum( stationary-graph-single-quotient, sum(
--   one-point-compactification( mad-psi-space), balogh-dowker))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness421 : (T0Space ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (T1Space
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (T2Space ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (T25Space
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (RegularSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (NormalSpace ((TopologyByExample.StationaryGraph.SpaceTS)
    ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(CompactSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) := ⟨fact775, fact778, fact779, fact782, fact784, fact789,
    fact790, fact791, fact792, fact793, fact797, fact798, fact799, fact804, fact806, fact808,
    fact809, fact810, fact811, fact813, fact814, fact815, fact816, fact817, fact818, fact820,
    fact822, fact823, fact826, fact827⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises421 : Core.studyRow ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) = (fun i ↦ (12058879 :
    Nat).testBit i.val) :=
  Core.mk_realises 12058879 (dec_true fact775) (dec_true fact778) (dec_true fact779) (dec_true
    fact782) (dec_true fact784) (dec_true fact789) (dec_true fact790) (dec_true fact791) (dec_false
    fact792) (dec_false fact793) (dec_false fact797) (dec_false fact798) (dec_false fact799)
    (dec_false fact804) (dec_false fact806) (dec_false fact808) (dec_false fact809) (dec_false
    fact810) (dec_false fact811) (dec_true fact813) (dec_true fact814) (dec_true fact815)
    (dec_false fact816) (dec_true fact817) (dec_false fact818) (dec_false fact820) (dec_false
    fact822) (dec_false fact823) (dec_false fact826) (dec_false fact827)

/-- Existence of the indicated topological profile. -/
theorem existsRow421 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (12058879 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))), inferInstance, realises421⟩
-- 110000000000000000000000000100: sum(half-disc, two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness427 : (T0Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (T1Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(RegularSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)))) := ⟨fact828, fact829, fact830, fact831, fact832,
    fact833, fact834, fact835, fact836, fact837, fact839, fact840, fact841, fact842, fact843,
    fact844, fact845, fact847, fact848, fact846, fact849, fact850, fact851, fact852, fact853,
    fact854, fact855, fact860, fact861, fact862⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises427 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)) = (fun i ↦ (134217731 : Nat).testBit i.val) :=
  Core.mk_realises 134217731 (dec_true fact828) (dec_true fact829) (dec_false fact830) (dec_false
    fact831) (dec_false fact832) (dec_false fact833) (dec_false fact834) (dec_false fact835)
    (dec_false fact836) (dec_false fact837) (dec_false fact839) (dec_false fact840) (dec_false
    fact841) (dec_false fact842) (dec_false fact843) (dec_false fact844) (dec_false fact845)
    (dec_false fact847) (dec_false fact848) (dec_false fact846) (dec_false fact849) (dec_false
    fact850) (dec_false fact851) (dec_false fact852) (dec_false fact853) (dec_false fact854)
    (dec_false fact855) (dec_true fact860) (dec_false fact861) (dec_false fact862)

/-- Existence of the indicated topological profile. -/
theorem existsRow427 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217731 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.TwoLimitSequence)), inferInstance,
    realises427⟩
-- 111000000000000000000000000100: sum(kirch-space, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness428 : (T0Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))
    ∧ (T1Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle))) ∧ (T2Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle))) ∧ (¬(T25Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(RegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)))) := ⟨fact863, fact864,
    fact865, fact866, fact867, fact868, fact869, fact870, fact871, fact872, fact875, fact876,
    fact877, fact878, fact879, fact880, fact881, fact883, fact884, fact882, fact885, fact886,
    fact887, fact888, fact889, fact890, fact891, fact892, fact893, fact894⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises428 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (134217735 : Nat).testBit i.val) :=
  Core.mk_realises 134217735 (dec_true fact863) (dec_true fact864) (dec_true fact865) (dec_false
    fact866) (dec_false fact867) (dec_false fact868) (dec_false fact869) (dec_false fact870)
    (dec_false fact871) (dec_false fact872) (dec_false fact875) (dec_false fact876) (dec_false
    fact877) (dec_false fact878) (dec_false fact879) (dec_false fact880) (dec_false fact881)
    (dec_false fact883) (dec_false fact884) (dec_false fact882) (dec_false fact885) (dec_false
    fact886) (dec_false fact887) (dec_false fact888) (dec_false fact889) (dec_false fact890)
    (dec_false fact891) (dec_true fact892) (dec_false fact893) (dec_false fact894)

/-- Existence of the indicated topological profile. -/
theorem existsRow428 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217735 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.WarsawCircle)), inferInstance, realises428⟩
-- 110000000010000000000000000100: wedge(half-disc, pathless-cone(two-limit-sequence))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness448 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) := ⟨fact897, fact899,
    fact901, fact903, fact905, fact906, fact907, fact908, fact909, fact910, fact912, fact918,
    fact920, fact921, fact923, fact925, fact927, fact928, fact929, fact926, fact930, fact931,
    fact932, fact933, fact934, fact935, fact936, fact938, fact939, fact940⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises448 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) = (fun i ↦ (134218755 : Nat).testBit i.val) :=
  Core.mk_realises 134218755 (dec_true fact897) (dec_true fact899) (dec_false fact901) (dec_false
    fact903) (dec_false fact905) (dec_false fact906) (dec_false fact907) (dec_false fact908)
    (dec_false fact909) (dec_false fact910) (dec_true fact912) (dec_false fact918) (dec_false
    fact920) (dec_false fact921) (dec_false fact923) (dec_false fact925) (dec_false fact927)
    (dec_false fact928) (dec_false fact929) (dec_false fact926) (dec_false fact930) (dec_false
    fact931) (dec_false fact932) (dec_false fact933) (dec_false fact934) (dec_false fact935)
    (dec_false fact936) (dec_true fact938) (dec_false fact939) (dec_false fact940)

/-- Existence of the indicated topological profile. -/
theorem existsRow448 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218755 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))), inferInstance, realises448⟩
-- 111000000010000000000000000100: wedge(kirch-space, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness449 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)))) := ⟨fact941, fact942,
    fact943, fact944, fact945, fact946, fact947, fact948, fact949, fact950, fact951, fact952,
    fact953, fact954, fact955, fact956, fact958, fact959, fact960, fact957, fact961, fact962,
    fact963, fact964, fact965, fact966, fact967, fact968, fact969, fact970⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises449 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)) = (fun i ↦ (134218759 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218759 (dec_true fact941) (dec_true fact942) (dec_true fact943) (dec_false
    fact944) (dec_false fact945) (dec_false fact946) (dec_false fact947) (dec_false fact948)
    (dec_false fact949) (dec_false fact950) (dec_true fact951) (dec_false fact952) (dec_false
    fact953) (dec_false fact954) (dec_false fact955) (dec_false fact956) (dec_false fact958)
    (dec_false fact959) (dec_false fact960) (dec_false fact957) (dec_false fact961) (dec_false
    fact962) (dec_false fact963) (dec_false fact964) (dec_false fact965) (dec_false fact966)
    (dec_false fact967) (dec_true fact968) (dec_false fact969) (dec_false fact970)

/-- Existence of the indicated topological profile. -/
theorem existsRow449 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218759 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.WarsawCircle)), inferInstance, realises449⟩
-- 000001111011000000000000000100: indiscrete-tail-blowup(wedge(long-line, warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness477 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) := ⟨fact972, fact973,
    fact977, fact978, fact979, fact981, fact983, fact985, fact987, fact989, fact991, fact975,
    fact976, fact993, fact995, fact996, fact997, fact998, fact999, fact1000, fact1001, fact1002,
    fact1003, fact1004, fact1005, fact1006, fact1007, fact1009, fact1011, fact1013⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises477 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (134221280 : Nat).testBit i.val) :=
  Core.mk_realises 134221280 (dec_false fact972) (dec_false fact973) (dec_false fact977) (dec_false
    fact978) (dec_false fact979) (dec_true fact981) (dec_true fact983) (dec_true fact985) (dec_true
    fact987) (dec_false fact989) (dec_true fact991) (dec_true fact975) (dec_false fact976)
    (dec_false fact993) (dec_false fact995) (dec_false fact996) (dec_false fact997) (dec_false
    fact998) (dec_false fact999) (dec_false fact1000) (dec_false fact1001) (dec_false fact1002)
    (dec_false fact1003) (dec_false fact1004) (dec_false fact1005) (dec_false fact1006) (dec_false
    fact1007) (dec_true fact1009) (dec_false fact1011) (dec_false fact1013)

/-- Existence of the indicated topological profile. -/
theorem existsRow477 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134221280 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))), inferInstance, realises477⟩
-- 110000000011100000000000000100: uniform-cone(ultrafilter-attachment-punctured-fan-point)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness481 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)))) := ⟨fact1016, fact1017, fact1019, fact1021,
    fact1023, fact1025, fact1027, fact1030, fact1032, fact1034, fact1036, fact1035, fact1037,
    fact1041, fact1043, fact1044, fact1046, fact1047, fact1048, fact1050, fact1054, fact1055,
    fact1056, fact1057, fact1053, fact1052, fact1059, fact1061, fact1064, fact1065⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises481 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)) = (fun i ↦ (134224899 : Nat).testBit i.val) :=
  Core.mk_realises 134224899 (dec_true fact1016) (dec_true fact1017) (dec_false fact1019)
    (dec_false fact1021) (dec_false fact1023) (dec_false fact1025) (dec_false fact1027) (dec_false
    fact1030) (dec_false fact1032) (dec_false fact1034) (dec_true fact1036) (dec_true fact1035)
    (dec_true fact1037) (dec_false fact1041) (dec_false fact1043) (dec_false fact1044) (dec_false
    fact1046) (dec_false fact1047) (dec_false fact1048) (dec_false fact1050) (dec_false fact1054)
    (dec_false fact1055) (dec_false fact1056) (dec_false fact1057) (dec_false fact1053) (dec_false
    fact1052) (dec_false fact1059) (dec_true fact1061) (dec_false fact1064) (dec_false fact1065)

/-- Existence of the indicated topological profile. -/
theorem existsRow481 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224899 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPoint)), inferInstance,
    realises481⟩
-- 100000011011100000000000000100: wedge(long-line, open-extension(warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness495 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) := ⟨fact1066, fact1068,
    fact1070, fact1072, fact1074, fact1076, fact1078, fact1079, fact1080, fact1081, fact1082,
    fact1083, fact1084, fact1085, fact1087, fact1089, fact1091, fact1092, fact1093, fact1094,
    fact1095, fact1096, fact1097, fact1098, fact1099, fact1100, fact1101, fact1104, fact1105,
    fact1106⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises495 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (134225281 : Nat).testBit i.val) :=
  Core.mk_realises 134225281 (dec_true fact1066) (dec_false fact1068) (dec_false fact1070)
    (dec_false fact1072) (dec_false fact1074) (dec_false fact1076) (dec_false fact1078) (dec_true
    fact1079) (dec_true fact1080) (dec_false fact1081) (dec_true fact1082) (dec_true fact1083)
    (dec_true fact1084) (dec_false fact1085) (dec_false fact1087) (dec_false fact1089) (dec_false
    fact1091) (dec_false fact1092) (dec_false fact1093) (dec_false fact1094) (dec_false fact1095)
    (dec_false fact1096) (dec_false fact1097) (dec_false fact1098) (dec_false fact1099) (dec_false
    fact1100) (dec_false fact1101) (dec_true fact1104) (dec_false fact1105) (dec_false fact1106)

/-- Existence of the indicated topological profile. -/
theorem existsRow495 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225281 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))), inferInstance,
    realises495⟩
-- 000001111011100000000000000100: indiscrete-loop-blowup(wedge(long-line, warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness496 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))))) := ⟨fact1107, fact1108,
    fact1109, fact1110, fact1111, fact1112, fact1113, fact1114, fact1115, fact1116, fact1117,
    fact1118, fact1120, fact1121, fact1122, fact1123, fact1124, fact1125, fact1126, fact1127,
    fact1128, fact1129, fact1130, fact1131, fact1132, fact1133, fact1134, fact1135, fact1136,
    fact1137⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises496 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (134225376 : Nat).testBit i.val) :=
  Core.mk_realises 134225376 (dec_false fact1107) (dec_false fact1108) (dec_false fact1109)
    (dec_false fact1110) (dec_false fact1111) (dec_true fact1112) (dec_true fact1113) (dec_true
    fact1114) (dec_true fact1115) (dec_false fact1116) (dec_true fact1117) (dec_true fact1118)
    (dec_true fact1120) (dec_false fact1121) (dec_false fact1122) (dec_false fact1123) (dec_false
    fact1124) (dec_false fact1125) (dec_false fact1126) (dec_false fact1127) (dec_false fact1128)
    (dec_false fact1129) (dec_false fact1130) (dec_false fact1131) (dec_false fact1132) (dec_false
    fact1133) (dec_false fact1134) (dec_true fact1135) (dec_false fact1136) (dec_false fact1137)

/-- Existence of the indicated topological profile. -/
theorem existsRow496 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225376 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))), inferInstance, realises496⟩
-- 111111111011100000000000000100: wedge(long-line, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness497 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)))) := ⟨fact1138, fact1139,
    fact1140, fact1141, fact1142, fact980, fact982, fact984, fact986, fact988, fact990, fact974,
    fact1119, fact992, fact994, fact1143, fact1144, fact1145, fact1146, fact1147, fact1148,
    fact1149, fact1150, fact1151, fact1152, fact1153, fact1154, fact1008, fact1010, fact1012⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises497 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)) = (fun i ↦ (134225407 :
    Nat).testBit i.val) :=
  Core.mk_realises 134225407 (dec_true fact1138) (dec_true fact1139) (dec_true fact1140) (dec_true
    fact1141) (dec_true fact1142) (dec_true fact980) (dec_true fact982) (dec_true fact984)
    (dec_true fact986) (dec_false fact988) (dec_true fact990) (dec_true fact974) (dec_true
    fact1119) (dec_false fact992) (dec_false fact994) (dec_false fact1143) (dec_false fact1144)
    (dec_false fact1145) (dec_false fact1146) (dec_false fact1147) (dec_false fact1148) (dec_false
    fact1149) (dec_false fact1150) (dec_false fact1151) (dec_false fact1152) (dec_false fact1153)
    (dec_false fact1154) (dec_true fact1008) (dec_false fact1010) (dec_false fact1012)

/-- Existence of the indicated topological profile. -/
theorem existsRow497 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225407 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle)), inferInstance, realises497⟩
-- 110000000011011000000000000100: wedge(hewitt-star-doubled-circle, telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness589 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.Telophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.Telophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.Telophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.Telophase)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.Telophase)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)))) := ⟨fact1159,
    fact1160, fact1161, fact1162, fact1163, fact1164, fact1165, fact1166, fact1167, fact1168,
    fact1171, fact1172, fact1174, fact1178, fact1179, fact1180, fact1185, fact1186, fact1187,
    fact1188, fact1189, fact1190, fact1191, fact1192, fact1193, fact1194, fact1195, fact1200,
    fact1201, fact1202⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises589 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)) = (fun i ↦
    (134245379 : Nat).testBit i.val) :=
  Core.mk_realises 134245379 (dec_true fact1159) (dec_true fact1160) (dec_false fact1161)
    (dec_false fact1162) (dec_false fact1163) (dec_false fact1164) (dec_false fact1165) (dec_false
    fact1166) (dec_false fact1167) (dec_false fact1168) (dec_true fact1171) (dec_true fact1172)
    (dec_false fact1174) (dec_true fact1178) (dec_true fact1179) (dec_false fact1180) (dec_false
    fact1185) (dec_false fact1186) (dec_false fact1187) (dec_false fact1188) (dec_false fact1189)
    (dec_false fact1190) (dec_false fact1191) (dec_false fact1192) (dec_false fact1193) (dec_false
    fact1194) (dec_false fact1195) (dec_true fact1200) (dec_false fact1201) (dec_false fact1202)

/-- Existence of the indicated topological profile. -/
theorem existsRow589 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245379 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.Telophase)), inferInstance, realises589⟩
-- 000001110011011000000000000100: indiscrete-tail-blowup(product(unit-interval, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness594 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (NormalSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval)
    × (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    ((unitInterval) × (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) := ⟨fact1204, fact1205, fact1209, fact1210, fact1211,
    fact1213, fact1215, fact1217, fact1219, fact1222, fact1224, fact1207, fact1208, fact1226,
    fact1228, fact1229, fact1230, fact1231, fact1232, fact1233, fact1234, fact1235, fact1236,
    fact1237, fact1238, fact1239, fact1240, fact1242, fact1245, fact1247⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises594 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))) = (fun i ↦ (134245600 : Nat).testBit i.val) :=
  Core.mk_realises 134245600 (dec_false fact1204) (dec_false fact1205) (dec_false fact1209)
    (dec_false fact1210) (dec_false fact1211) (dec_true fact1213) (dec_true fact1215) (dec_true
    fact1217) (dec_false fact1219) (dec_false fact1222) (dec_true fact1224) (dec_true fact1207)
    (dec_false fact1208) (dec_true fact1226) (dec_true fact1228) (dec_false fact1229) (dec_false
    fact1230) (dec_false fact1231) (dec_false fact1232) (dec_false fact1233) (dec_false fact1234)
    (dec_false fact1235) (dec_false fact1236) (dec_false fact1237) (dec_false fact1238) (dec_false
    fact1239) (dec_false fact1240) (dec_true fact1242) (dec_false fact1245) (dec_false fact1247)

/-- Existence of the indicated topological profile. -/
theorem existsRow594 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245600 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp ((unitInterval) × (TopologyByExample.LongLine))),
    inferInstance, realises594⟩
-- 000001110011111000000000000100: indiscrete-loop-blowup(product(unit-interval, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness606 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))))) := ⟨fact1248, fact1249, fact1252, fact1253, fact1254,
    fact1255, fact1256, fact1257, fact1258, fact1259, fact1260, fact1261, fact1263, fact1264,
    fact1250, fact1251, fact1265, fact1266, fact1267, fact1268, fact1269, fact1270, fact1271,
    fact1272, fact1273, fact1274, fact1275, fact1276, fact1277, fact1278⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises606 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))) = (fun i ↦ (134249696 : Nat).testBit i.val) :=
  Core.mk_realises 134249696 (dec_false fact1248) (dec_false fact1249) (dec_false fact1252)
    (dec_false fact1253) (dec_false fact1254) (dec_true fact1255) (dec_true fact1256) (dec_true
    fact1257) (dec_false fact1258) (dec_false fact1259) (dec_true fact1260) (dec_true fact1261)
    (dec_true fact1263) (dec_true fact1264) (dec_true fact1250) (dec_false fact1251) (dec_false
    fact1265) (dec_false fact1266) (dec_false fact1267) (dec_false fact1268) (dec_false fact1269)
    (dec_false fact1270) (dec_false fact1271) (dec_false fact1272) (dec_false fact1273) (dec_false
    fact1274) (dec_false fact1275) (dec_true fact1276) (dec_false fact1277) (dec_false fact1278)

/-- Existence of the indicated topological profile. -/
theorem existsRow606 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249696 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (TopologyByExample.LongLine))),
    inferInstance, realises606⟩
-- 000001110011111100000000000100: product(unit-interval, product(indiscrete-pair, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness648 : (¬(T0Space ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧ (RegularSpace
    ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (NormalSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace ((unitInterval) × ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) ×
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace ((unitInterval)
    × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.ArcConnectedSpace ((unitInterval) ×
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace
    ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ×
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ×
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧
    (¬(TotallyDisconnectedSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace ((unitInterval) × ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ×
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧
    (¬(DiscreteTopology ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace ((unitInterval) × ((WithTopology Bool ⊤)
    × (TopologyByExample.LongLine))))) := ⟨fact1281, fact1282, fact1283, fact1284, fact1285,
    fact1286, fact1287, fact1290, fact1291, fact1292, fact1293, fact1294, fact1295, fact1296,
    fact1297, fact1298, fact1300, fact1301, fact1302, fact1303, fact1304, fact1305, fact1306,
    fact1307, fact1308, fact1309, fact1310, fact1311, fact1312, fact1313⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises648 : Core.studyRow ((unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) = (fun i ↦ (134282464 : Nat).testBit i.val) :=
  Core.mk_realises 134282464 (dec_false fact1281) (dec_false fact1282) (dec_false fact1283)
    (dec_false fact1284) (dec_false fact1285) (dec_true fact1286) (dec_true fact1287) (dec_true
    fact1290) (dec_false fact1291) (dec_false fact1292) (dec_true fact1293) (dec_true fact1294)
    (dec_true fact1295) (dec_true fact1296) (dec_true fact1297) (dec_true fact1298) (dec_false
    fact1300) (dec_false fact1301) (dec_false fact1302) (dec_false fact1303) (dec_false fact1304)
    (dec_false fact1305) (dec_false fact1306) (dec_false fact1307) (dec_false fact1308) (dec_false
    fact1309) (dec_false fact1310) (dec_true fact1311) (dec_false fact1312) (dec_false fact1313)

/-- Existence of the indicated topological profile. -/
theorem existsRow648 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282464 : Nat).testBit i.val) :=
  ⟨((unitInterval) × ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))), inferInstance,
    realises648⟩
-- 111111110011111100000000000100: product(unit-interval, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness649 : (T0Space ((unitInterval) × (TopologyByExample.LongLine))) ∧ (T1Space
    ((unitInterval) × (TopologyByExample.LongLine))) ∧ (T2Space ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (T25Space ((unitInterval) × (TopologyByExample.LongLine))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) × (TopologyByExample.LongLine)))
    ∧ (RegularSpace ((unitInterval) × (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace
    ((unitInterval) × (TopologyByExample.LongLine))) ∧ (NormalSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (¬(CompletelyNormalSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.PathPreconnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.ArcConnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (LocallyConnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) × (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace ((unitInterval)
    × (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ScatteredSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) × (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) × (TopologyByExample.LongLine))) ∧
    (¬(CompactSpace ((unitInterval) × (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    ((unitInterval) × (TopologyByExample.LongLine)))) := ⟨fact1314, fact1315, fact1316, fact1317,
    fact1318, fact1212, fact1214, fact1216, fact1218, fact1221, fact1223, fact1206, fact1262,
    fact1225, fact1227, fact1319, fact1320, fact1321, fact1322, fact1323, fact1324, fact1325,
    fact1326, fact1327, fact1328, fact1329, fact1330, fact1241, fact1244, fact1246⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises649 : Core.studyRow ((unitInterval) × (TopologyByExample.LongLine)) = (fun i ↦
    (134282495 : Nat).testBit i.val) :=
  Core.mk_realises 134282495 (dec_true fact1314) (dec_true fact1315) (dec_true fact1316) (dec_true
    fact1317) (dec_true fact1318) (dec_true fact1212) (dec_true fact1214) (dec_true fact1216)
    (dec_false fact1218) (dec_false fact1221) (dec_true fact1223) (dec_true fact1206) (dec_true
    fact1262) (dec_true fact1225) (dec_true fact1227) (dec_true fact1319) (dec_false fact1320)
    (dec_false fact1321) (dec_false fact1322) (dec_false fact1323) (dec_false fact1324) (dec_false
    fact1325) (dec_false fact1326) (dec_false fact1327) (dec_false fact1328) (dec_false fact1329)
    (dec_false fact1330) (dec_true fact1241) (dec_false fact1244) (dec_false fact1246)

/-- Existence of the indicated topological profile. -/
theorem existsRow649 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282495 : Nat).testBit i.val) :=
  ⟨((unitInterval) × (TopologyByExample.LongLine)), inferInstance, realises649⟩
-- 110000000000000000010000000100: sum( ultrafilter-attachment-punctured-fan-point,
--   ultrafilter-attachment-punctured-fan-point)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness743 : (T0Space ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (T1Space
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint))) ∧
    (¬(T2Space ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(T25Space
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(RegularSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(NormalSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint))) ∧
    (¬(CompactSpace ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint))))
    := ⟨fact1331, fact1332, fact1333, fact1334, fact1335, fact1336, fact1337, fact1338, fact1339,
    fact1340, fact1341, fact1342, fact1343, fact1344, fact1345, fact1347, fact1348, fact1349,
    fact1350, fact1352, fact1357, fact1359, fact1361, fact1363, fact1365, fact1366, fact1367,
    fact1368, fact1369, fact1370⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises743 : Core.studyRow ((TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)) = (fun i ↦ (134742019 : Nat).testBit i.val) :=
  Core.mk_realises 134742019 (dec_true fact1331) (dec_true fact1332) (dec_false fact1333)
    (dec_false fact1334) (dec_false fact1335) (dec_false fact1336) (dec_false fact1337) (dec_false
    fact1338) (dec_false fact1339) (dec_false fact1340) (dec_false fact1341) (dec_false fact1342)
    (dec_false fact1343) (dec_false fact1344) (dec_false fact1345) (dec_false fact1347) (dec_false
    fact1348) (dec_false fact1349) (dec_false fact1350) (dec_true fact1352) (dec_false fact1357)
    (dec_false fact1359) (dec_false fact1361) (dec_false fact1363) (dec_false fact1365) (dec_false
    fact1366) (dec_false fact1367) (dec_true fact1368) (dec_false fact1369) (dec_false fact1370)

/-- Existence of the indicated topological profile. -/
theorem existsRow743 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742019 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.UltrafilterCap.fanPoint) ⊕ (TopologyByExample.UltrafilterCap.fanPoint)),
    inferInstance, realises743⟩
-- 110000000010000000010000000100: wedge( ultrafilter-attachment-punctured-fan-point,
--   ultrafilter-attachment-punctured-fan-point)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness753 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)))) := ⟨fact1372, fact1373, fact1374, fact1375,
    fact1376, fact1377, fact1378, fact1379, fact1380, fact1381, fact1382, fact1384, fact1386,
    fact1387, fact1388, fact1389, fact1391, fact1392, fact1393, fact1394, fact1395, fact1396,
    fact1397, fact1398, fact1399, fact1400, fact1401, fact1402, fact1403, fact1404⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises753 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)) = (fun
    i ↦ (134743043 : Nat).testBit i.val) :=
  Core.mk_realises 134743043 (dec_true fact1372) (dec_true fact1373) (dec_false fact1374)
    (dec_false fact1375) (dec_false fact1376) (dec_false fact1377) (dec_false fact1378) (dec_false
    fact1379) (dec_false fact1380) (dec_false fact1381) (dec_true fact1382) (dec_false fact1384)
    (dec_false fact1386) (dec_false fact1387) (dec_false fact1388) (dec_false fact1389) (dec_false
    fact1391) (dec_false fact1392) (dec_false fact1393) (dec_true fact1394) (dec_false fact1395)
    (dec_false fact1396) (dec_false fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false
    fact1400) (dec_false fact1401) (dec_true fact1402) (dec_false fact1403) (dec_false fact1404)

/-- Existence of the indicated topological profile. -/
theorem existsRow753 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743043 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCap.fanPoint)
    (TopologyByExample.UltrafilterCap.fanPoint)), inferInstance, realises753⟩
-- 111101000010000000010000000100: pathless-cone(thomas-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness757 : (T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (RegularSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(CompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)))) := ⟨fact1405,
    fact1406, fact1407, fact1408, fact1409, fact1410, fact1411, fact1412, fact1414, fact1416,
    fact1417, fact1421, fact1422, fact1427, fact1428, fact1429, fact1419, fact1430, fact1433,
    fact1418, fact1438, fact1439, fact1440, fact1441, fact1437, fact1442, fact1443, fact1444,
    fact1445, fact1447⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises757 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)) = (fun i ↦ (134743087 : Nat).testBit i.val) :=
  Core.mk_realises 134743087 (dec_true fact1405) (dec_true fact1406) (dec_true fact1407) (dec_true
    fact1408) (dec_false fact1409) (dec_true fact1410) (dec_false fact1411) (dec_false fact1412)
    (dec_false fact1414) (dec_false fact1416) (dec_true fact1417) (dec_false fact1421) (dec_false
    fact1422) (dec_false fact1427) (dec_false fact1428) (dec_false fact1429) (dec_false fact1419)
    (dec_false fact1430) (dec_false fact1433) (dec_true fact1418) (dec_false fact1438) (dec_false
    fact1439) (dec_false fact1440) (dec_false fact1441) (dec_false fact1437) (dec_false fact1442)
    (dec_false fact1443) (dec_true fact1444) (dec_false fact1445) (dec_false fact1447)

/-- Existence of the indicated topological profile. -/
theorem existsRow757 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743087 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.ThomasCorkscrew.Space)), inferInstance,
    realises757⟩
-- 110000000010000010010000000100: ultrafilter-attachment-punctured-fan-point

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness783 : (T0Space TopologyByExample.UltrafilterCap.fanPoint) ∧ (T1Space
    TopologyByExample.UltrafilterCap.fanPoint) ∧ (¬(T2Space
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(T25Space
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCap.fanPoint) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCap.fanPoint)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCap.fanPoint)) := ⟨fact1015, fact1014, fact1018, fact1020,
    fact1022, fact1024, fact1026, fact1029, fact1031, fact1033, fact1353, fact1383, fact1385,
    fact1040, fact1042, fact1346, fact1038, fact1354, fact1039, fact1351, fact1356, fact1358,
    fact1360, fact1362, fact1364, fact1051, fact1058, fact1060, fact1063, fact1062⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises783 : Core.studyRow (TopologyByExample.UltrafilterCap.fanPoint) = (fun i ↦
    (134808579 : Nat).testBit i.val) :=
  Core.mk_realises 134808579 (dec_true fact1015) (dec_true fact1014) (dec_false fact1018)
    (dec_false fact1020) (dec_false fact1022) (dec_false fact1024) (dec_false fact1026) (dec_false
    fact1029) (dec_false fact1031) (dec_false fact1033) (dec_true fact1353) (dec_false fact1383)
    (dec_false fact1385) (dec_false fact1040) (dec_false fact1042) (dec_false fact1346) (dec_true
    fact1038) (dec_false fact1354) (dec_false fact1039) (dec_true fact1351) (dec_false fact1356)
    (dec_false fact1358) (dec_false fact1360) (dec_false fact1362) (dec_false fact1364) (dec_false
    fact1051) (dec_false fact1058) (dec_true fact1060) (dec_false fact1063) (dec_false fact1062)

/-- Existence of the indicated topological profile. -/
theorem existsRow783 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808579 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCap.fanPoint), inferInstance, realises783⟩
-- 111000000010000010010000000100: swingle-arens-global

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness784 : (T0Space TopologyByExample.SwingleArensGlobal) ∧ (T1Space
    TopologyByExample.SwingleArensGlobal) ∧ (T2Space TopologyByExample.SwingleArensGlobal) ∧
    (¬(T25Space TopologyByExample.SwingleArensGlobal)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.SwingleArensGlobal)) ∧
    (¬(RegularSpace TopologyByExample.SwingleArensGlobal)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(NormalSpace TopologyByExample.SwingleArensGlobal))
    ∧ (¬(CompletelyNormalSpace TopologyByExample.SwingleArensGlobal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (PreconnectedSpace
    TopologyByExample.SwingleArensGlobal) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.SwingleArensGlobal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleArensGlobal) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(DiscreteTopology
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleArensGlobal)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleArensGlobal) ∧ (¬(CompactSpace TopologyByExample.SwingleArensGlobal))
    ∧ (¬(ParacompactSpace TopologyByExample.SwingleArensGlobal)) := ⟨fact1450, fact1449, fact1448,
    fact1451, fact1452, fact1453, fact1454, fact1456, fact1457, fact1458, fact1460, fact1462,
    fact1463, fact1464, fact1465, fact1466, fact1459, fact1467, fact1461, fact1468, fact1471,
    fact1472, fact1473, fact1474, fact1475, fact1477, fact1478, fact1479, fact1480, fact1481⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises784 : Core.studyRow (TopologyByExample.SwingleArensGlobal) = (fun i ↦ (134808583 :
    Nat).testBit i.val) :=
  Core.mk_realises 134808583 (dec_true fact1450) (dec_true fact1449) (dec_true fact1448) (dec_false
    fact1451) (dec_false fact1452) (dec_false fact1453) (dec_false fact1454) (dec_false fact1456)
    (dec_false fact1457) (dec_false fact1458) (dec_true fact1460) (dec_false fact1462) (dec_false
    fact1463) (dec_false fact1464) (dec_false fact1465) (dec_false fact1466) (dec_true fact1459)
    (dec_false fact1467) (dec_false fact1461) (dec_true fact1468) (dec_false fact1471) (dec_false
    fact1472) (dec_false fact1473) (dec_false fact1474) (dec_false fact1475) (dec_false fact1477)
    (dec_false fact1478) (dec_true fact1479) (dec_false fact1480) (dec_false fact1481)

/-- Existence of the indicated topological profile. -/
theorem existsRow784 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808583 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SwingleArensGlobal), inferInstance, realises784⟩
-- 111100000010000010010000000100: swingle-scott-global

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness785 : (T0Space TopologyByExample.SwingleScottGlobal) ∧ (T1Space
    TopologyByExample.SwingleScottGlobal) ∧ (T2Space TopologyByExample.SwingleScottGlobal) ∧
    (T25Space TopologyByExample.SwingleScottGlobal) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.SwingleScottGlobal)) ∧
    (¬(RegularSpace TopologyByExample.SwingleScottGlobal)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(NormalSpace TopologyByExample.SwingleScottGlobal))
    ∧ (¬(CompletelyNormalSpace TopologyByExample.SwingleScottGlobal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (PreconnectedSpace
    TopologyByExample.SwingleScottGlobal) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.SwingleScottGlobal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleScottGlobal) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(DiscreteTopology
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleScottGlobal)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleScottGlobal) ∧ (¬(CompactSpace TopologyByExample.SwingleScottGlobal))
    ∧ (¬(ParacompactSpace TopologyByExample.SwingleScottGlobal)) := ⟨fact1485, fact1484, fact1483,
    fact1482, fact1486, fact1487, fact1488, fact1490, fact1491, fact1492, fact1494, fact1496,
    fact1497, fact1498, fact1499, fact1500, fact1493, fact1501, fact1495, fact1502, fact1505,
    fact1506, fact1507, fact1508, fact1510, fact1509, fact1511, fact1512, fact1513, fact1514⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises785 : Core.studyRow (TopologyByExample.SwingleScottGlobal) = (fun i ↦ (134808591 :
    Nat).testBit i.val) :=
  Core.mk_realises 134808591 (dec_true fact1485) (dec_true fact1484) (dec_true fact1483) (dec_true
    fact1482) (dec_false fact1486) (dec_false fact1487) (dec_false fact1488) (dec_false fact1490)
    (dec_false fact1491) (dec_false fact1492) (dec_true fact1494) (dec_false fact1496) (dec_false
    fact1497) (dec_false fact1498) (dec_false fact1499) (dec_false fact1500) (dec_true fact1493)
    (dec_false fact1501) (dec_false fact1495) (dec_true fact1502) (dec_false fact1505) (dec_false
    fact1506) (dec_false fact1507) (dec_false fact1508) (dec_false fact1510) (dec_false fact1509)
    (dec_false fact1511) (dec_true fact1512) (dec_false fact1513) (dec_false fact1514)

/-- Existence of the indicated topological profile. -/
theorem existsRow785 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808591 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SwingleScottGlobal), inferInstance, realises785⟩
-- 111110000010000010010000000100: swingle-power-global

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness786 : (T0Space TopologyByExample.SwinglePowerGlobal) ∧ (T1Space
    TopologyByExample.SwinglePowerGlobal) ∧ (T2Space TopologyByExample.SwinglePowerGlobal) ∧
    (T25Space TopologyByExample.SwinglePowerGlobal) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwinglePowerGlobal) ∧ (¬(RegularSpace TopologyByExample.SwinglePowerGlobal))
    ∧ (¬(CompletelyRegularSpace TopologyByExample.SwinglePowerGlobal)) ∧ (¬(NormalSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (PreconnectedSpace
    TopologyByExample.SwinglePowerGlobal) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.SwinglePowerGlobal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwinglePowerGlobal) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(DiscreteTopology
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwinglePowerGlobal)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwinglePowerGlobal) ∧ (¬(CompactSpace TopologyByExample.SwinglePowerGlobal))
    ∧ (¬(ParacompactSpace TopologyByExample.SwinglePowerGlobal)) := ⟨fact1519, fact1518, fact1517,
    fact1516, fact1515, fact1520, fact1521, fact1523, fact1524, fact1525, fact1527, fact1532,
    fact1531, fact1534, fact1535, fact1538, fact1526, fact1528, fact1533, fact1539, fact1540,
    fact1541, fact1542, fact1543, fact1537, fact1536, fact1544, fact1545, fact1547, fact1548⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises786 : Core.studyRow (TopologyByExample.SwinglePowerGlobal) = (fun i ↦ (134808607 :
    Nat).testBit i.val) :=
  Core.mk_realises 134808607 (dec_true fact1519) (dec_true fact1518) (dec_true fact1517) (dec_true
    fact1516) (dec_true fact1515) (dec_false fact1520) (dec_false fact1521) (dec_false fact1523)
    (dec_false fact1524) (dec_false fact1525) (dec_true fact1527) (dec_false fact1532) (dec_false
    fact1531) (dec_false fact1534) (dec_false fact1535) (dec_false fact1538) (dec_true fact1526)
    (dec_false fact1528) (dec_false fact1533) (dec_true fact1539) (dec_false fact1540) (dec_false
    fact1541) (dec_false fact1542) (dec_false fact1543) (dec_false fact1537) (dec_false fact1536)
    (dec_false fact1544) (dec_true fact1545) (dec_false fact1547) (dec_false fact1548)

/-- Existence of the indicated topological profile. -/
theorem existsRow786 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808607 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SwinglePowerGlobal), inferInstance, realises786⟩
-- 110000000010000010110000000100: ultrafilter-doubled-rationals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness811 : (T0Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧ (T1Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧ (¬(T2Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧ (¬(T25Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(RegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(CompletelyRegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(NormalSpace TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals))
    ∧ (¬(CompletelyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(PerfectlyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (PreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(LocallyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(LocallyPathConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (TopologyByExample.BiconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧
    (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧
    (¬(TotallyDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TotallySeparatedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(ZeroDimensionalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(DiscreteTopology
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) ∧
    (¬(CompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) ∧
    (¬(ParacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) := ⟨fact1550,
    fact1549, fact1551, fact1552, fact1553, fact1554, fact1555, fact1562, fact1563, fact1564,
    fact1565, fact1570, fact1571, fact1572, fact1573, fact1574, fact1566, fact1568, fact1556,
    fact1567, fact1576, fact1577, fact1578, fact1579, fact1575, fact1580, fact1581, fact1582,
    fact1560, fact1559⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises811 : Core.studyRow
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) = (fun i ↦
    (135070723 : Nat).testBit i.val) :=
  Core.mk_realises 135070723 (dec_true fact1550) (dec_true fact1549) (dec_false fact1551)
    (dec_false fact1552) (dec_false fact1553) (dec_false fact1554) (dec_false fact1555) (dec_false
    fact1562) (dec_false fact1563) (dec_false fact1564) (dec_true fact1565) (dec_false fact1570)
    (dec_false fact1571) (dec_false fact1572) (dec_false fact1573) (dec_false fact1574) (dec_true
    fact1566) (dec_false fact1568) (dec_true fact1556) (dec_true fact1567) (dec_false fact1576)
    (dec_false fact1577) (dec_false fact1578) (dec_false fact1579) (dec_false fact1575) (dec_false
    fact1580) (dec_false fact1581) (dec_true fact1582) (dec_false fact1560) (dec_false fact1559)

/-- Existence of the indicated topological profile. -/
theorem existsRow811 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135070723 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals), inferInstance,
    realises811⟩
-- 111000000010000010110000000100: ultrafilter-corkscrew-tree-non-urysohn

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness812 : (T0Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧ (T1Space
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧ (T2Space
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧ (¬(T25Space
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) := ⟨fact1585, fact1584, fact1583,
    fact1586, fact1587, fact1588, fact1589, fact1596, fact1597, fact1598, fact1599, fact1594,
    fact1593, fact1600, fact1601, fact1602, fact1591, fact1603, fact1590, fact1604, fact1605,
    fact1606, fact1607, fact1608, fact1610, fact1612, fact1613, fact1614, fact1615, fact1616⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises812 : Core.studyRow (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) = (fun
    i ↦ (135070727 : Nat).testBit i.val) :=
  Core.mk_realises 135070727 (dec_true fact1585) (dec_true fact1584) (dec_true fact1583) (dec_false
    fact1586) (dec_false fact1587) (dec_false fact1588) (dec_false fact1589) (dec_false fact1596)
    (dec_false fact1597) (dec_false fact1598) (dec_true fact1599) (dec_false fact1594) (dec_false
    fact1593) (dec_false fact1600) (dec_false fact1601) (dec_false fact1602) (dec_true fact1591)
    (dec_false fact1603) (dec_true fact1590) (dec_true fact1604) (dec_false fact1605) (dec_false
    fact1606) (dec_false fact1607) (dec_false fact1608) (dec_false fact1610) (dec_false fact1612)
    (dec_false fact1613) (dec_true fact1614) (dec_false fact1615) (dec_false fact1616)

/-- Existence of the indicated topological profile. -/
theorem existsRow812 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135070727 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn), inferInstance, realises812⟩
-- 111100000010000010110000000100: ultrafilter-corkscrew-tree-irregular-lattice

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness813 : (T0Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧
    (T1Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧ (T2Space
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧ (T25Space
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (TopologyByExample.BiconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)
    ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)) := ⟨fact1620, fact1619, fact1618,
    fact1617, fact1623, fact1624, fact1625, fact1630, fact1631, fact1632, fact1633, fact1628,
    fact1627, fact1634, fact1635, fact1636, fact1626, fact1637, fact1621, fact1638, fact1639,
    fact1640, fact1641, fact1642, fact1644, fact1643, fact1645, fact1646, fact1647, fact1648⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises813 : Core.studyRow (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) =
    (fun i ↦ (135070735 : Nat).testBit i.val) :=
  Core.mk_realises 135070735 (dec_true fact1620) (dec_true fact1619) (dec_true fact1618) (dec_true
    fact1617) (dec_false fact1623) (dec_false fact1624) (dec_false fact1625) (dec_false fact1630)
    (dec_false fact1631) (dec_false fact1632) (dec_true fact1633) (dec_false fact1628) (dec_false
    fact1627) (dec_false fact1634) (dec_false fact1635) (dec_false fact1636) (dec_true fact1626)
    (dec_false fact1637) (dec_true fact1621) (dec_true fact1638) (dec_false fact1639) (dec_false
    fact1640) (dec_false fact1641) (dec_false fact1642) (dec_false fact1644) (dec_false fact1643)
    (dec_false fact1645) (dec_true fact1646) (dec_false fact1647) (dec_false fact1648)

/-- Existence of the indicated topological profile. -/
theorem existsRow813 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135070735 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice), inferInstance, realises813⟩
-- 111101000010000010110000000100: ultrafilter-corkscrew-tree-unit

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness814 : (T0Space TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧ (T1Space
    TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧ (T2Space
    TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧ (T25Space
    TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(DiscreteTopology TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) ∧ (¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit)) := ⟨fact1650, fact1649, fact1653, fact1652,
    fact1656, fact1651, fact1657, fact1659, fact1660, fact1661, fact1662, fact1665, fact1666,
    fact1669, fact1670, fact1672, fact1663, fact1673, fact1654, fact1664, fact1674, fact1675,
    fact1676, fact1677, fact1671, fact1679, fact1680, fact1681, fact1683, fact1684⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises814 : Core.studyRow (TopologyByExample.UltrafilterCorkscrewTreeUnit) = (fun i ↦
    (135070767 : Nat).testBit i.val) :=
  Core.mk_realises 135070767 (dec_true fact1650) (dec_true fact1649) (dec_true fact1653) (dec_true
    fact1652) (dec_false fact1656) (dec_true fact1651) (dec_false fact1657) (dec_false fact1659)
    (dec_false fact1660) (dec_false fact1661) (dec_true fact1662) (dec_false fact1665) (dec_false
    fact1666) (dec_false fact1669) (dec_false fact1670) (dec_false fact1672) (dec_true fact1663)
    (dec_false fact1673) (dec_true fact1654) (dec_true fact1664) (dec_false fact1674) (dec_false
    fact1675) (dec_false fact1676) (dec_false fact1677) (dec_false fact1671) (dec_false fact1679)
    (dec_false fact1680) (dec_true fact1681) (dec_false fact1683) (dec_false fact1684)

/-- Existence of the indicated topological profile. -/
theorem existsRow814 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135070767 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCorkscrewTreeUnit), inferInstance, realises814⟩
-- 110000000000000000011000000100: sum(omega-one, countable-power(two-limit-sequence))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness820 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T25Space ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(NormalSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence)))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))))) := ⟨fact1686, fact1688, fact1690, fact1692, fact1694,
    fact1696, fact1698, fact1700, fact1703, fact1706, fact1712, fact1713, fact1714, fact1717,
    fact1720, fact1722, fact1723, fact1724, fact1727, fact1729, fact1708, fact1731, fact1733,
    fact1735, fact1711, fact1738, fact1741, fact1746, fact1747, fact1748⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises820 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))) = (fun i ↦ (135790595 : Nat).testBit i.val) :=
  Core.mk_realises 135790595 (dec_true fact1686) (dec_true fact1688) (dec_false fact1690)
    (dec_false fact1692) (dec_false fact1694) (dec_false fact1696) (dec_false fact1698) (dec_false
    fact1700) (dec_false fact1703) (dec_false fact1706) (dec_false fact1712) (dec_false fact1713)
    (dec_false fact1714) (dec_false fact1717) (dec_false fact1720) (dec_false fact1722) (dec_false
    fact1723) (dec_false fact1724) (dec_false fact1727) (dec_true fact1729) (dec_true fact1708)
    (dec_false fact1731) (dec_false fact1733) (dec_false fact1735) (dec_false fact1711) (dec_false
    fact1738) (dec_false fact1741) (dec_true fact1746) (dec_false fact1747) (dec_false fact1748)

/-- Existence of the indicated topological profile. -/
theorem existsRow820 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790595 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (ℕ → (TopologyByExample.TwoLimitSequence))), inferInstance,
    realises820⟩
-- 111101000000000000011000000100: sum(rationals, thomas-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness824 : (T0Space ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T1Space ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T2Space ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T25Space ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (RegularSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(CompletelyRegularSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(NormalSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ)
    ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space))))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (TotallyDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(TotallySeparatedSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(DiscreteTopology ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))
    ∧ (¬(CompactSpace ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) := ⟨fact1749, fact1750, fact1751, fact1752,
    fact1753, fact1754, fact1755, fact1756, fact1757, fact1758, fact1760, fact1761, fact1762,
    fact1763, fact1764, fact1765, fact1766, fact1767, fact1768, fact1769, fact1770, fact1771,
    fact1772, fact1773, fact1774, fact1775, fact1776, fact1777, fact1778, fact1779⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises824 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)) = (fun i ↦
    (135790639 : Nat).testBit i.val) :=
  Core.mk_realises 135790639 (dec_true fact1749) (dec_true fact1750) (dec_true fact1751) (dec_true
    fact1752) (dec_false fact1753) (dec_true fact1754) (dec_false fact1755) (dec_false fact1756)
    (dec_false fact1757) (dec_false fact1758) (dec_false fact1760) (dec_false fact1761) (dec_false
    fact1762) (dec_false fact1763) (dec_false fact1764) (dec_false fact1765) (dec_false fact1766)
    (dec_false fact1767) (dec_false fact1768) (dec_true fact1769) (dec_true fact1770) (dec_false
    fact1771) (dec_false fact1772) (dec_false fact1773) (dec_false fact1774) (dec_false fact1775)
    (dec_false fact1776) (dec_true fact1777) (dec_false fact1778) (dec_false fact1779)

/-- Existence of the indicated topological profile. -/
theorem existsRow824 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790639 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)), inferInstance, realises824⟩
-- 110000000000000000011001000100: sum(omega-one, two-limit-sequence)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15
