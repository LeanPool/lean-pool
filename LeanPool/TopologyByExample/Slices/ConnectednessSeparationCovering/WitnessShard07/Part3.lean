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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KhalimskySequenceInterval
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard07.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact537 Shared02.fact815
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(CompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ParacompactSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared02.fact818 Shared03.fact523 Shared02.fact832
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(T0Space (sp77)) :=
  have _h4725 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4726 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(T1Space (sp77)) :=
  have _h4729 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4730 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(T2Space (sp77)) :=
  have _h4733 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4734 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(T25Space (sp77)) :=
  have _h4737 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4738 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp77)) :=
  have _h4741 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4742 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(RegularSpace (sp77)) :=
  have _h4745 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4746 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic93 _ _ _ Shared03.fact548 («conditional_rule.product-regular» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(CompletelyRegularSpace (sp77)) :=
  have _h4749 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4750 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic93 _ _ _ Shared03.fact535 («conditional_rule.product-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(NormalSpace (sp77)) :=
  have _h4753 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared03.fact528 («conditional_rule.product-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(CompletelyNormalSpace (sp77)) :=
  have _h4756 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared03.fact532 («conditional_rule.product-completely-normal-second-factor» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(PerfectlyNormalSpace (sp77)) :=
  have _h4759 : Nonempty (WithTopology Bool ⊤) := condition1577
  propLogic28 _ _ Shared03.fact547 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : PreconnectedSpace (sp77) :=
  propLogic49 _ _ _ Shared03.fact615 Shared03.fact524 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : TopologyByExample.PathPreconnectedSpace (sp77) :=
  propLogic49 _ _ _ Shared03.fact634 Shared03.fact546 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact2296 : Countable (sp77) :=
  propLogic49 _ _ _ Shared03.fact595 Shared03.fact525 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(DiscreteTopology (sp77)) :=
  have _h4770 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

private theorem fact2298 : ¬(Subsingleton (sp77)) :=
  propLogic1 _ _ fact2297 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic12 _ _ _ fact2296 fact2298 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : LocallyConnectedSpace (sp77) :=
  propLogic49 _ _ _ Shared03.fact631 Shared03.fact545 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : LocallyPathConnectedSpace (sp77) :=
  propLogic49 _ _ _ Shared03.fact630 Shared03.fact544 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact2302 : Cardinal.mk TopologyByExample.KhalimskyLine < Cardinal.continuum :=
  propLogic3 _ _ Shared03.fact525 (fun _ ↦
    «conditional_rule.countable-implies-cardinality-less-than-c» (X :=
    (TopologyByExample.KhalimskyLine)))

private theorem fact2303 : Cardinal.mk (sp77) < Cardinal.continuum :=
  propLogic49 _ _ _ Shared01.fact419 fact2302 (fun h1 h2 ↦
    «conditional_rule.product-cardinality-less-than-c» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)) (h1 := h1) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp77)) :=
  propLogic48 _ _ _ fact2303 fact2297 (fun _ h2 ↦
    «conditional_rule.locally-arc-connected-less-than-continuum-implies-discrete» (X := (sp77)) (h2
    := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic194 _ _ _ Shared03.fact597 Shared03.fact518
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic1 _ _ fact2305 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : TopologyByExample.StronglyConnectedSpace (sp77) :=
  propLogic49 _ _ _ Shared03.fact624 Shared03.fact526 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  have _h4791 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4792 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TotallyDisconnectedSpace (sp77)) :=
  have _h4795 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4796 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(TotallySeparatedSpace (sp77)) :=
  have _h4799 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4800 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(ZeroDimensionalSpace (sp77)) :=
  have _h4803 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4804 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic93 _ _ _ Shared03.fact554 («conditional_rule.product-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  have _h4807 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4808 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  have _h4811 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4812 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  have _h4815 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4816 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 Shared03.fact537
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(CompactSpace (sp77)) :=
  have _h4821 : Nonempty (WithTopology Bool ⊤) := condition1577
  have _h4822 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic93 _ _ _ Shared03.fact522 («conditional_rule.product-compact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ParacompactSpace (sp77) :=
  propLogic101 _ _ _ Shared03.fact689 Shared03.fact523
    («conditional_rule.product-compact-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : T0Space (sp46) :=
  propLogic178 _ _ fact1919 fact1919 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(T1Space (sp46)) :=
  propLogic179 _ _ fact1926 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(T2Space (sp46)) :=
  propLogic179 _ _ fact1930 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(T25Space (sp46)) :=
  propLogic179 _ _ fact1932 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic179 _ _ fact1934 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(RegularSpace (sp46)) :=
  propLogic179 _ _ fact1936 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic179 _ _ fact1938 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(NormalSpace (sp46)) :=
  propLogic179 _ _ fact1929 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic179 _ _ fact1941 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic179 _ _ fact1943 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(PreconnectedSpace (sp46)) :=
  have _h4847 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  have _h4848 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h4851 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  have _h4852 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact2329 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic179 _ _ fact1923 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic179 _ _ fact1949 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact1949 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic179 _ _ fact2333 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact2328 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ParacompactSpace (sp46) :=
  propLogic178 _ _ fact1928 fact1928 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : TopologyByExample.ScatteredSpace (sp46) :=
  propLogic178 _ _ fact1918 fact1918 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(CompactSpace (sp46)) :=
  propLogic179 _ _ fact1969 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic174 _ _ _ _ fact2336 fact2337 fact2338 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h4875 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  have _h4876 : Nonempty TopologyByExample.KhalimskySequenceInterval := condition1952
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact1926 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic179 _ _ fact2341 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic179 _ _ fact1925 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TotallySeparatedSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact1930 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic179 _ _ fact2344 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

private theorem fact2346 : ¬(IndiscreteTopology TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact1969 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(ZeroDimensionalSpace TopologyByExample.KhalimskySequenceInterval) :=
  propLogic9 _ _ _ fact1921 fact2346 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic179 _ _ fact2347 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(DiscreteTopology (sp46)) :=
  propLogic179 _ _ fact1924 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic179 _ _ fact1961 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic179 _ _ fact1964 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic178 _ _ fact1967 fact1967 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskySequenceInterval)) (Y :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic8 _ _ _ fact1918 fact1922 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic0 _ _ fact2353 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic8 _ _ _ fact1918 fact1922 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KhalimskySequenceInterval) :=
  propLogic1 _ _ fact2355 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KhalimskySequenceInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : T0Space (sp62) :=
  propLogic138 _ _ _ Shared03.fact533 Shared03.fact901 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(T1Space (sp62)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(T2Space (sp62)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(T25Space (sp62)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(RegularSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(NormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

private theorem condition2367 : Nonempty TopologyByExample.KhalimskyOmegaOne := by
  have h4932 : Nonempty TopologyByExample.KhalimskyOmegaOne := inferInstance
  exact h4932

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(PreconnectedSpace (sp62)) :=
  have _h4931 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4933 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h4936 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4937 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2369 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : LocallyConnectedSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact545 Shared03.fact891 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic97 _ _ _ Shared03.fact888 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact2368 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic8 _ _ _ fact2371 fact2369 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h4952 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h4953 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : TopologyByExample.ScatteredSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact516 Shared03.fact869 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(DiscreteTopology (sp62)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact537 Shared00.fact518
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(CompactSpace (sp62)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ParacompactSpace (sp62) :=
  propLogic138 _ _ _ Shared03.fact523 Shared00.fact526 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : T0Space (sp56) :=
  propLogic137 _ _ _ Shared02.fact261 Shared03.fact902 («conditional_rule.sum-t0» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(T1Space (sp56)) :=
  propLogic93 _ _ _ Shared03.fact903 («conditional_rule.sum-t1» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(T2Space (sp56)) :=
  propLogic93 _ _ _ Shared03.fact904 («conditional_rule.sum-t2» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(T25Space (sp56)) :=
  propLogic93 _ _ _ Shared03.fact908 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact884 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(RegularSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact899 («conditional_rule.sum-regular» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact880 («conditional_rule.sum-completely-regular» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : NormalSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact268 Shared03.fact895 («conditional_rule.sum-normal» (X := (ℕ)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact879 («conditional_rule.sum-completely-normal» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact898 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : LocallyConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact265 Shared03.fact892 («conditional_rule.sum-locally-connected» (X
    := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : TopologyByExample.ScatteredSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact243 Shared03.fact870 («conditional_rule.sum-scattered» (X := (ℕ))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  propLogic176 _ _ _ Shared03.fact707 («conditional_rule.sum-strongly-connected-summands» (X :=
    (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(PreconnectedSpace (sp56)) :=
  propLogic238 _ _ _ _ fact2398 fact2399 fact2400 (fun _ _ _ ↦
    «conditional_rule.connected-locally-connected-scattered-implies-strongly-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  propLogic8 _ _ _ fact2399 fact2400 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact2402 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact893 («conditional_rule.sum-locally-path-connected» (X := (ℕ)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact890 («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic8 _ _ _ fact2398 fact2400 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic8 _ _ _ fact2398 fact2404 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact906 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact905 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact907 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact909 («conditional_rule.sum-zero-dimensional» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(DiscreteTopology (sp56)) :=
  propLogic93 _ _ _ Shared03.fact872 («conditional_rule.sum-discrete» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact894 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic93 _ _ _ Shared03.fact876 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared03.fact688 Shared03.fact883
    («conditional_rule.sum-countably-metacompact» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(CompactSpace (sp56)) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ParacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared03.fact699 Shared03.fact896 («conditional_rule.sum-paracompact» (X :=
    (ℕ)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : T0Space (sp64) :=
  propLogic178 _ _ Shared03.fact533 Shared03.fact533 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(T1Space (sp64)) :=
  propLogic179 _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(T2Space (sp64)) :=
  propLogic179 _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(T25Space (sp64)) :=
  propLogic179 _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(RegularSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(CompletelyRegularSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(NormalSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(PreconnectedSpace (sp64)) :=
  have _h5058 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h5059 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h5062 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h5063 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact2429 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : LocallyConnectedSpace (sp64) :=
  propLogic178 _ _ Shared03.fact545 Shared03.fact545 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : LocallyPathConnectedSpace (sp64) :=
  propLogic178 _ _ Shared03.fact544 Shared03.fact544 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact2428 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic8 _ _ _ fact2431 fact2429 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h5078 : Nonempty TopologyByExample.KhalimskyLine := condition654
  have _h5079 : Nonempty TopologyByExample.KhalimskyLine := condition654
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : TopologyByExample.ScatteredSpace (sp64) :=
  propLogic178 _ _ Shared03.fact516 Shared03.fact516 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(DiscreteTopology (sp64)) :=
  propLogic179 _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic178 _ _ Shared03.fact537 Shared03.fact537 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(CompactSpace (sp64)) :=
  propLogic179 _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ParacompactSpace (sp64) :=
  propLogic178 _ _ Shared03.fact523 Shared03.fact523 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : T0Space (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact533 Shared03.fact901
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(T1Space (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact550 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(T2Space (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact529 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(T25Space (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact553 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(RegularSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact548 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(NormalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact528 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : PreconnectedSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact524 Shared03.fact886
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact887
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : LocallyConnectedSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact545 Shared03.fact891
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact888
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  have _h5136 : Nontrivial TopologyByExample.KhalimskyOmegaOne := condition691
  propLogic69 _ _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact524 Shared03.fact886
    Shared03.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact2464 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : TopologyByExample.StronglyConnectedSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact526 Shared00.fact513
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : TopologyByExample.ScatteredSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact516 Shared03.fact869
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(DiscreteTopology (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact537 Shared00.fact518
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(CompactSpace (sp36)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ParacompactSpace (sp36) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 fact650 Shared03.fact523 Shared00.fact526
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : T0Space (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact533 Shared03.fact902
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(T1Space (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(T2Space (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(T25Space (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(RegularSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(NormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact524 Shared03.fact881
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact546 Shared03.fact897
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : LocallyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact545 Shared03.fact892
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact893
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic8 _ _ _ fact2491 fact2492 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic175 _ _ _ _ fact2479 fact2494 fact2486 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp10))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : TopologyByExample.StronglyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact526 Shared03.fact900
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : TopologyByExample.ScatteredSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact516 Shared03.fact870
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact537 Shared03.fact883
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(CompactSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ParacompactSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact885 Shared03.fact523 Shared03.fact896
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(T0Space (sp38)) :=
  propLogic47 _ _ Shared02.fact818 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(T1Space (sp38)) :=
  propLogic1 _ _ fact2508 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp38)))

private theorem fact2510 : WeaklyLocallyCompactSpace (sp74) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.KirchSpace)))

private theorem fact2511 : WeaklyLocallyCompactSpace (sp38) :=
  propLogic45 _ _ _ Shared02.fact818 fact2510
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(RegularSpace (sp38)) :=
  propLogic46 _ _ _ Shared02.fact818 Shared02.fact835
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(T2Space (sp38)) :=
  propLogic39 _ _ _ fact2511 fact2512 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(T25Space (sp38)) :=
  propLogic1 _ _ fact2513 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic0 _ _ fact2514 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic44 _ _ _ Shared02.fact818 Shared02.fact812
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : NormalSpace (sp38) :=
  propLogic45 _ _ _ Shared02.fact818 Shared02.fact831
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic44 _ _ _ Shared02.fact818 Shared02.fact811
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic46 _ _ _ Shared02.fact818 Shared02.fact834
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : PreconnectedSpace (sp38) :=
  propLogic43 _ _ _ Shared02.fact818 Shared02.fact813
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : TopologyByExample.PathPreconnectedSpace (sp38) :=
  propLogic45 _ _ _ Shared02.fact818 Shared02.fact833
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic44 _ _ _ Shared02.fact818 Shared02.fact802
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : LocallyConnectedSpace (sp38) :=
  propLogic45 _ _ _ Shared02.fact818 Shared02.fact827
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic46 _ _ _ Shared02.fact818 Shared02.fact829
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic47 _ _ Shared02.fact818
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic24 _ _ Shared02.fact818 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact2526 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  propLogic47 _ _ Shared02.fact818
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic47 _ _ Shared02.fact818
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2529 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic1 _ _ fact2513 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic47 _ _ Shared02.fact818 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic0 _ _ fact2508 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(DiscreteTopology (sp38)) :=
  propLogic0 _ _ fact2532 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic0 _ _ fact2512 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic8 _ _ _ fact2523 fact2524 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic43 _ _ _ Shared02.fact818 Shared02.fact815
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : CompactSpace (sp38) :=
  propLogic43 _ _ _ Shared02.fact818 Shared02.fact803
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ParacompactSpace (sp38) :=
  propLogic45 _ _ _ Shared02.fact818 Shared02.fact832
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : T0Space (sp69) :=
  propLogic105 _ _ Shared03.fact901 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(T1Space (sp69)) :=
  propLogic107 _ _ Shared00.fact532 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(T2Space (sp69)) :=
  propLogic32 _ _ Shared00.fact524 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(T25Space (sp69)) :=
  propLogic107 _ _ Shared00.fact534 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic107 _ _ Shared00.fact522 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : ¬(RegularSpace (sp69)) :=
  propLogic32 _ _ Shared00.fact528 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic107 _ _ Shared00.fact515 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(NormalSpace (sp69)) :=
  propLogic32 _ _ Shared03.fact877 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic32 _ _ Shared03.fact878 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic13 _ _ Shared00.fact527 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : PreconnectedSpace (sp69) :=
  propLogic3 _ _ fact2550 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : TopologyByExample.ArcConnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : LocallyConnectedSpace (sp69) :=
  propLogic4 _ _ Shared03.fact891 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : ¬(LocallyPathConnectedSpace (sp69)) :=
  propLogic32 _ _ Shared03.fact888
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic0 _ _ fact2554 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  have _h5321 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact2556 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  have _h5326 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic1 _ _ fact2541 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic1 _ _ fact2541 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic1 _ _ fact2542 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(ZeroDimensionalSpace (sp69)) :=
  have _h5335 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  have _h5338 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic32 _ _ Shared00.fact525 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact2564 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic32 _ _ Shared00.fact509
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic105 _ _ Shared00.fact518 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : CompactSpace (sp69) :=
  have _h5349 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic4 _ _ Shared00.fact504 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ParacompactSpace (sp69) :=
  propLogic14 _ _ Shared00.fact526 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : T0Space (sp80) :=
  propLogic14 _ _ Shared03.fact901 («conditional_rule.countable-power-t0» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(T1Space (sp80)) :=
  propLogic13 _ _ Shared00.fact532 («conditional_rule.countable-power-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(T2Space (sp80)) :=
  propLogic13 _ _ Shared00.fact524 («conditional_rule.countable-power-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(T25Space (sp80)) :=
  propLogic13 _ _ Shared00.fact534 («conditional_rule.countable-power-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact522 («conditional_rule.countable-power-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(RegularSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact528 («conditional_rule.countable-power-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(CompletelyRegularSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact515 («conditional_rule.countable-power-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(NormalSpace (sp80)) :=
  propLogic32 _ _ Shared03.fact877 («conditional_rule.countable-power-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(CompletelyNormalSpace (sp80)) :=
  propLogic32 _ _ Shared03.fact878 («conditional_rule.countable-power-completely-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(PerfectlyNormalSpace (sp80)) :=
  propLogic32 _ _ Shared00.fact527 («conditional_rule.countable-power-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : PreconnectedSpace (sp80) :=
  propLogic14 _ _ Shared03.fact886 («conditional_rule.countable-power-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TopologyByExample.PathPreconnectedSpace (sp80)) :=
  propLogic13 _ _ Shared03.fact887 («conditional_rule.countable-power-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(TopologyByExample.ArcConnectedSpace (sp80)) :=
  propLogic0 _ _ fact2581 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : LocallyConnectedSpace (sp80) :=
  propLogic59 _ _ _ Shared03.fact891 Shared03.fact886
    («conditional_rule.countable-power-locally-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(LocallyPathConnectedSpace (sp80)) :=
  propLogic19 _ _ _ Shared03.fact887 («conditional_rule.countable-power-locally-path-connected» (X
    := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp80)) :=
  propLogic0 _ _ fact2584 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp80)))

private theorem fact2586 : ¬(TopologyByExample.HasCountableDispersionSet (sp80)) :=
  propLogic239 _ _ _ Shared00.fact531 («conditional_rule.countable-power-not-cds-of-not-td» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : ¬(TopologyByExample.HasDispersionPoint (sp80)) :=
  propLogic1 _ _ fact2586 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(TopologyByExample.BiconnectedSpace (sp80)) :=
  propLogic175 _ _ _ _ fact2571 fact2587 fact2578 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp80))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : TopologyByExample.StronglyConnectedSpace (sp80) :=
  propLogic14 _ _ Shared00.fact513 («conditional_rule.countable-power-strongly-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact530 («conditional_rule.countable-power-totally-path-disconnected» (X
    := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TotallyDisconnectedSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact531 («conditional_rule.countable-power-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(TotallySeparatedSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact533 («conditional_rule.countable-power-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(ZeroDimensionalSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact519 («conditional_rule.countable-power-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(TopologyByExample.ScatteredSpace (sp80)) :=
  propLogic16 _ _ Shared00.fact521 («conditional_rule.countable-power-scattered» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(DiscreteTopology (sp80)) :=
  propLogic16 _ _ Shared00.fact521 («conditional_rule.countable-power-discrete» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(TopologicalSpace.MetrizableSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact525 («conditional_rule.countable-power-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp80)) :=
  propLogic13 _ _ Shared00.fact509 («conditional_rule.countable-power-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : CompactSpace (sp80) :=
  propLogic14 _ _ Shared00.fact504 («conditional_rule.countable-power-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

private theorem fact2599 : CountablyCompactSpace (sp80) :=
  propLogic4 _ _ fact2598 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (sp80)))

private theorem fact2600 : TopologyByExample.CountablyParacompactSpace (sp80) :=
  propLogic4 _ _ fact2599 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : TopologyByExample.CountablyMetacompactSpace (sp80) :=
  propLogic3 _ _ fact2600 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ParacompactSpace (sp80) :=
  propLogic4 _ _ fact2598 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp80)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(T0Space (sp48)) :=
  propLogic13 _ _ fact1578 («conditional_rule.open-extension-t0» (X := (sp78)))

private theorem condition2604 : Nonempty (sp78) := by
  have h5423 : Nonempty (WithTopology Bool ⊤) := condition1577
  let : Nonempty (WithTopology Bool ⊤) := h5423
  have h5424 : Nonempty TopologyByExample.KirchSpace := condition1067
  let : Nonempty TopologyByExample.KirchSpace := h5424
  have h5422 : Nonempty (sp78) := inferInstance
  exact h5422

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(T1Space (sp48)) :=
  have _h5425 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(T2Space (sp48)) :=
  have _h5428 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(T25Space (sp48)) :=
  have _h5431 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  have _h5434 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(RegularSpace (sp48)) :=
  have _h5437 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(CompletelyRegularSpace (sp48)) :=
  have _h5440 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : NormalSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic13 _ _ fact1586 («conditional_rule.open-extension-completely-normal» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(PerfectlyNormalSpace (sp48)) :=
  have _h5447 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : PreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (sp78)))

private theorem fact2616 : Countable (sp78) :=
  propLogic49 _ _ _ Shared03.fact595 Shared02.fact797 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.KirchSpace)))

private theorem fact2617 : Countable (sp48) :=
  propLogic14 _ _ fact2616 («conditional_rule.open-extension-countable» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(DiscreteTopology (sp48)) :=
  have _h5460 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (sp78)))

private theorem fact2619 : ¬(Subsingleton (sp48)) :=
  propLogic1 _ _ fact2618 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TopologyByExample.ArcConnectedSpace (sp48)) :=
  propLogic12 _ _ _ fact2617 fact2619 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : LocallyConnectedSpace (sp48) :=
  propLogic14 _ _ fact1591 («conditional_rule.open-extension-locally-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(LocallyPathConnectedSpace (sp48)) :=
  propLogic13 _ _ fact1592 («conditional_rule.open-extension-locally-path-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp48)) :=
  propLogic129 _ _ _ fact1593 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic182 _ _ _ fact1588 fact1594 («conditional_rule.open-extension-biconnected-reflection» (X
    := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic62 _ _ fact1598 («conditional_rule.open-extension-dispersion-point» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : TopologyByExample.StronglyConnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  have _h5477 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(TotallyDisconnectedSpace (sp48)) :=
  have _h5480 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(TotallySeparatedSpace (sp48)) :=
  have _h5483 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h5486 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  propLogic13 _ _ fact1601 («conditional_rule.open-extension-scattered» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  have _h5491 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  have _h5494 : Nonempty (sp78) := condition2604
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (sp78)))

private theorem fact2634 : TopologyByExample.CountablyParacompactSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic3 _ _ fact2634 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : CompactSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ParacompactSpace (sp48) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic182 _ _ _ Shared02.fact820 Shared01.fact465
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : T0Space (sp55) :=
  propLogic178 _ _ Shared03.fact901 Shared03.fact901 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(T1Space (sp55)) :=
  propLogic179 _ _ Shared00.fact532 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(T2Space (sp55)) :=
  propLogic179 _ _ Shared00.fact524 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(T25Space (sp55)) :=
  propLogic179 _ _ Shared00.fact534 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact522 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(RegularSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact528 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact515 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(NormalSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact877 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact878 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact527 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(PreconnectedSpace (sp55)) :=
  have _h5527 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  have _h5528 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyOmegaOne))
    (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h5531 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  have _h5532 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact2650 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : LocallyConnectedSpace (sp55) :=
  propLogic178 _ _ Shared03.fact891 Shared03.fact891 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact888 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic179 _ _ Shared03.fact889 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact2649 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic8 _ _ _ fact2652 fact2650 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h5547 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  have _h5548 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2367
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact530 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact531 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact533 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact519 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : TopologyByExample.ScatteredSpace (sp55) :=
  propLogic178 _ _ Shared03.fact869 Shared03.fact869 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(DiscreteTopology (sp55)) :=
  propLogic179 _ _ Shared00.fact520 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact525 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic179 _ _ Shared00.fact509 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic178 _ _ Shared00.fact518 Shared00.fact518 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : CompactSpace (sp55) :=
  propLogic178 _ _ Shared00.fact504 Shared00.fact504 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : ParacompactSpace (sp55) :=
  propLogic178 _ _ Shared00.fact526 Shared00.fact526 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : T0Space (sp4) :=
  propLogic72 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact901 Shared02.fact869
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(T1Space (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact532 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(T2Space (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact524 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(T25Space (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact534 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact522
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyOmegaOne))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(RegularSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact528 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact515
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(NormalSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact877 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact878
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact527
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : PreconnectedSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact886 Shared02.fact849
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : ¬(TopologyByExample.PathPreconnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact887
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KhalimskyOmegaOne) :=
  propLogic0 _ _ Shared03.fact887 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected»
    (X := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(TopologyByExample.ArcConnectedSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact650 Shared02.fact852 fact2681 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(LocallyConnectedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact650 Shared02.fact852 Shared02.fact861
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact888
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyOmegaOne))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact889
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

private theorem fact2686 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))) :=
  have _h5609 : Nonempty TopologyByExample.IrregularLattice := condition356
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.IrregularLattice)))

private theorem fact2687 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) :=
  propLogic62 _ _ fact2686 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h5612 : Nontrivial TopologyByExample.KhalimskyOmegaOne := condition691
  propLogic69 _ _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact886 Shared02.fact849 fact2687
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact2688 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : TopologyByExample.StronglyConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact513 Shared02.fact866
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact530
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact531
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact533
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact519
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : TopologyByExample.ScatteredSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact650 Shared02.fact852 Shared03.fact869 Shared02.fact865
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : ¬(DiscreteTopology (sp4)) :=
  propLogic114 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact520
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact525
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact509
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact518 Shared02.fact851
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : CompactSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact504 Shared02.fact848
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ParacompactSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact650 Shared02.fact852 Shared00.fact526 Shared02.fact862
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KhalimskyOmegaOne) :=
  propLogic1 _ _ Shared00.fact503 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic182 _ _ _ Shared03.fact886 Shared00.fact503
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic62 _ _ Shared00.fact531 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.KhalimskyOmegaOne)))
-- 000000010011111000000000000000: wedge( rudin-arc-space, indiscrete-loop-blowup( open-extension(
--   interlocking-interval)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness163 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))))) := ⟨fact2, fact4, fact9, fact11, fact13, fact14,
    fact16, fact18, fact20, fact22, fact24, fact26, fact28, fact30, fact32, fact34, fact38, fact39,
    fact41, fact43, fact45, fact47, fact49, fact51, fact53, fact55, fact57, fact58, fact59, fact60⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises163 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) = (fun i ↦ (31872
    : Nat).testBit i.val) :=
  Core.mk_realises 31872 (dec_false fact2) (dec_false fact4) (dec_false fact9) (dec_false fact11)
    (dec_false fact13) (dec_false fact14) (dec_false fact16) (dec_true fact18) (dec_false fact20)
    (dec_false fact22) (dec_true fact24) (dec_true fact26) (dec_true fact28) (dec_true fact30)
    (dec_true fact32) (dec_false fact34) (dec_false fact38) (dec_false fact39) (dec_false fact41)
    (dec_false fact43) (dec_false fact45) (dec_false fact47) (dec_false fact49) (dec_false fact51)
    (dec_false fact53) (dec_false fact55) (dec_false fact57) (dec_false fact58) (dec_false fact59)
    (dec_false fact60)

/-- Existence of the indicated topological profile. -/
theorem existsRow163 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31872
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))), inferInstance, realises163⟩
-- 000000010011111100000000000000: wedge( rudin-arc-space, wedge( open-extension( countable-power(
--   interlocking-interval)), continuum-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness202 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))))) := ⟨fact63,
    fact65, fact70, fact73, fact82, fact90, fact93, fact96, fact97, fact98, fact100, fact102,
    fact104, fact106, fact108, fact110, fact116, fact117, fact118, fact119, fact120, fact121,
    fact122, fact123, fact124, fact125, fact126, fact127, fact128, fact129⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises202 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (ℕ → (TopologyByExample.InterlockingInterval)))
    (TopologyByExample.ContinuumCube))) = (fun i ↦ (64640 : Nat).testBit i.val) :=
  Core.mk_realises 64640 (dec_false fact63) (dec_false fact65) (dec_false fact70) (dec_false
    fact73) (dec_false fact82) (dec_false fact90) (dec_false fact93) (dec_true fact96) (dec_false
    fact97) (dec_false fact98) (dec_true fact100) (dec_true fact102) (dec_true fact104) (dec_true
    fact106) (dec_true fact108) (dec_true fact110) (dec_false fact116) (dec_false fact117)
    (dec_false fact118) (dec_false fact119) (dec_false fact120) (dec_false fact121) (dec_false
    fact122) (dec_false fact123) (dec_false fact124) (dec_false fact125) (dec_false fact126)
    (dec_false fact127) (dec_false fact128) (dec_false fact129)

/-- Existence of the indicated topological profile. -/
theorem existsRow202 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64640
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (ℕ →
    (TopologyByExample.InterlockingInterval))) (TopologyByExample.ContinuumCube))), inferInstance,
    realises202⟩
-- 100000011010000011000000000000: wedge(knaster-balogh-bouquet, open-extension(rationals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness212 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))))) := ⟨fact135, fact136, fact137, fact138, fact139,
    fact140, fact141, fact144, fact145, fact149, fact153, fact159, fact164, fact166, fact168,
    fact170, fact172, fact171, fact173, fact174, fact176, fact178, fact180, fact182, fact183,
    fact185, fact187, fact188, fact192, fact194⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises212 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Balogh.Bouquet) (TopologyByExample.OpenExtension (ℚ))) = (fun i ↦ (198017 :
    Nat).testBit i.val) :=
  Core.mk_realises 198017 (dec_true fact135) (dec_false fact136) (dec_false fact137) (dec_false
    fact138) (dec_false fact139) (dec_false fact140) (dec_false fact141) (dec_true fact144)
    (dec_true fact145) (dec_false fact149) (dec_true fact153) (dec_false fact159) (dec_false
    fact164) (dec_false fact166) (dec_false fact168) (dec_false fact170) (dec_true fact172)
    (dec_true fact171) (dec_false fact173) (dec_false fact174) (dec_false fact176) (dec_false
    fact178) (dec_false fact180) (dec_false fact182) (dec_false fact183) (dec_false fact185)
    (dec_false fact187) (dec_false fact188) (dec_false fact192) (dec_false fact194)

/-- Existence of the indicated topological profile. -/
theorem existsRow212 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (198017
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Balogh.Bouquet)
    (TopologyByExample.OpenExtension (ℚ))), inferInstance, realises212⟩
-- 111100000011100000100000000000: wedge( wedge( hewitt-condensed-rudin-arc, hewitt-condensed-comb),
--   k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness232 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨fact196, fact198, fact200, fact202,
    fact208, fact209, fact211, fact214, fact216, fact218, fact219, fact220, fact221, fact222,
    fact223, fact225, fact227, fact228, fact229, fact231, fact233, fact235, fact237, fact240,
    fact241, fact242, fact244, fact245, fact248, fact250⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises232 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) (TopologyByExample.KModifiedHewittCorkscrew.Space)) =
    (fun i ↦ (269327 : Nat).testBit i.val) :=
  Core.mk_realises 269327 (dec_true fact196) (dec_true fact198) (dec_true fact200) (dec_true
    fact202) (dec_false fact208) (dec_false fact209) (dec_false fact211) (dec_false fact214)
    (dec_false fact216) (dec_false fact218) (dec_true fact219) (dec_true fact220) (dec_true
    fact221) (dec_false fact222) (dec_false fact223) (dec_false fact225) (dec_false fact227)
    (dec_false fact228) (dec_true fact229) (dec_false fact231) (dec_false fact233) (dec_false
    fact235) (dec_false fact237) (dec_false fact240) (dec_false fact241) (dec_false fact242)
    (dec_false fact244) (dec_false fact245) (dec_false fact248) (dec_false fact250)

/-- Existence of the indicated topological profile. -/
theorem existsRow232 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269327
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))
    (TopologyByExample.KModifiedHewittCorkscrew.Space)), inferInstance, realises232⟩
-- 111100000010010000100000000000: wedge(hewitt-tpd-rudin-bernstein, k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness243 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨fact251, fact252, fact253, fact254,
    fact255, fact256, fact257, fact258, fact259, fact260, fact261, fact262, fact263, fact264,
    fact265, fact266, fact267, fact268, fact269, fact270, fact271, fact272, fact273, fact274,
    fact275, fact276, fact277, fact278, fact279, fact280⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises243 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) = (fun i ↦ (271375 : Nat).testBit i.val) :=
  Core.mk_realises 271375 (dec_true fact251) (dec_true fact252) (dec_true fact253) (dec_true
    fact254) (dec_false fact255) (dec_false fact256) (dec_false fact257) (dec_false fact258)
    (dec_false fact259) (dec_false fact260) (dec_true fact261) (dec_false fact262) (dec_false
    fact263) (dec_true fact264) (dec_false fact265) (dec_false fact266) (dec_false fact267)
    (dec_false fact268) (dec_true fact269) (dec_false fact270) (dec_false fact271) (dec_false
    fact272) (dec_false fact273) (dec_false fact274) (dec_false fact275) (dec_false fact276)
    (dec_false fact277) (dec_false fact278) (dec_false fact279) (dec_false fact280)

/-- Existence of the indicated topological profile. -/
theorem existsRow243 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271375
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)), inferInstance, realises243⟩
-- 111100000011110000100000000000: wedge( wedge( hewitt-condensed-rudin-arc,
--   k-modified-hewitt-corkscrew), hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness258 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact281, fact282, fact283, fact285,
    fact286, fact288, fact289, fact290, fact291, fact292, fact293, fact294, fact295, fact296,
    fact297, fact298, fact302, fact303, fact304, fact305, fact306, fact307, fact308, fact309,
    fact310, fact311, fact312, fact313, fact314, fact315⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises258 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦ (277519 : Nat).testBit i.val) :=
  Core.mk_realises 277519 (dec_true fact281) (dec_true fact282) (dec_true fact283) (dec_true
    fact285) (dec_false fact286) (dec_false fact288) (dec_false fact289) (dec_false fact290)
    (dec_false fact291) (dec_false fact292) (dec_true fact293) (dec_true fact294) (dec_true
    fact295) (dec_true fact296) (dec_false fact297) (dec_false fact298) (dec_false fact302)
    (dec_false fact303) (dec_true fact304) (dec_false fact305) (dec_false fact306) (dec_false
    fact307) (dec_false fact308) (dec_false fact309) (dec_false fact310) (dec_false fact311)
    (dec_false fact312) (dec_false fact313) (dec_false fact314) (dec_false fact315)

/-- Existence of the indicated topological profile. -/
theorem existsRow258 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277519
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises258⟩
-- 111100000011111100100000000000: wedge(hewitt-condensed-rudin-arc, k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness288 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨Shared03.fact1217, Shared03.fact1218,
    Shared03.fact1219, fact284, fact316, fact287, fact317, fact318, fact319, fact320,
    Shared03.fact1209, Shared03.fact1214, Shared03.fact1208, Shared03.fact1213, fact321, fact322,
    fact299, fact300, Shared03.fact1215, fact323, fact324, fact325, fact326, fact327, fact328,
    fact329, fact330, Shared03.fact1210, fact331, fact332⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises288 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    = (fun i ↦ (326671 : Nat).testBit i.val) :=
  Core.mk_realises 326671 (dec_true Shared03.fact1217) (dec_true Shared03.fact1218) (dec_true
    Shared03.fact1219) (dec_true fact284) (dec_false fact316) (dec_false fact287) (dec_false
    fact317) (dec_false fact318) (dec_false fact319) (dec_false fact320) (dec_true
    Shared03.fact1209) (dec_true Shared03.fact1214) (dec_true Shared03.fact1208) (dec_true
    Shared03.fact1213) (dec_true fact321) (dec_true fact322) (dec_false fact299) (dec_false
    fact300) (dec_true Shared03.fact1215) (dec_false fact323) (dec_false fact324) (dec_false
    fact325) (dec_false fact326) (dec_false fact327) (dec_false fact328) (dec_false fact329)
    (dec_false fact330) (dec_false Shared03.fact1210) (dec_false fact331) (dec_false fact332)

/-- Existence of the indicated topological profile. -/
theorem existsRow288 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326671
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)), inferInstance, realises288⟩
-- 111110000000000000010000000000: wedge(rudin-dowker-space, pathless-cone(irregular-lattice))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness300 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) := ⟨fact335, fact337,
    fact339, fact341, fact343, fact345, fact347, fact349, fact351, fact353, fact354, fact360,
    fact362, fact364, fact366, fact368, fact369, fact370, fact373, fact374, fact379, fact381,
    fact383, fact385, fact386, fact388, fact390, fact391, fact393, fact395⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises300 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) = (fun i ↦ (524319 : Nat).testBit i.val) :=
  Core.mk_realises 524319 (dec_true fact335) (dec_true fact337) (dec_true fact339) (dec_true
    fact341) (dec_true fact343) (dec_false fact345) (dec_false fact347) (dec_false fact349)
    (dec_false fact351) (dec_false fact353) (dec_false fact354) (dec_false fact360) (dec_false
    fact362) (dec_false fact364) (dec_false fact366) (dec_false fact368) (dec_false fact369)
    (dec_false fact370) (dec_false fact373) (dec_true fact374) (dec_false fact379) (dec_false
    fact381) (dec_false fact383) (dec_false fact385) (dec_false fact386) (dec_false fact388)
    (dec_false fact390) (dec_false fact391) (dec_false fact393) (dec_false fact395)

/-- Existence of the indicated topological profile. -/
theorem existsRow300 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524319
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))), inferInstance,
    realises300⟩
-- 111100000000010000010000000000: sum(k-modified-hewitt-bernstein-tpd, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness317 : (T0Space ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T25Space
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact399, fact400, fact403, fact404, fact411,
    fact412, fact414, fact417, fact419, fact421, fact424, fact425, fact426, fact428, fact430,
    fact432, fact433, fact434, fact435, fact436, fact439, fact441, fact443, fact445, fact446,
    fact447, fact449, fact450, fact453, fact455⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises317 : Core.studyRow ((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (532495 : Nat).testBit i.val) :=
  Core.mk_realises 532495 (dec_true fact399) (dec_true fact400) (dec_true fact403) (dec_true
    fact404) (dec_false fact411) (dec_false fact412) (dec_false fact414) (dec_false fact417)
    (dec_false fact419) (dec_false fact421) (dec_false fact424) (dec_false fact425) (dec_false
    fact426) (dec_true fact428) (dec_false fact430) (dec_false fact432) (dec_false fact433)
    (dec_false fact434) (dec_false fact435) (dec_true fact436) (dec_false fact439) (dec_false
    fact441) (dec_false fact443) (dec_false fact445) (dec_false fact446) (dec_false fact447)
    (dec_false fact449) (dec_false fact450) (dec_false fact453) (dec_false fact455)

/-- Existence of the indicated topological profile. -/
theorem existsRow317 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532495
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KModifiedHewittBernsteinTPD.Space) ⊕
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises317⟩
-- 111110000000010000010000000000: sum(irregular-lattice-bernstein-space, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness318 : (T0Space ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (T2Space ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T25Space
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (¬(RegularSpace ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact459, fact460, fact464, fact465, fact466,
    fact468, fact470, fact473, fact475, fact477, fact479, fact480, fact481, fact483, fact487,
    fact489, fact490, fact491, fact492, fact493, fact496, fact498, fact500, fact502, fact503,
    fact504, fact506, fact507, fact510, fact512⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises318 : Core.studyRow ((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (532511 : Nat).testBit i.val) :=
  Core.mk_realises 532511 (dec_true fact459) (dec_true fact460) (dec_true fact464) (dec_true
    fact465) (dec_true fact466) (dec_false fact468) (dec_false fact470) (dec_false fact473)
    (dec_false fact475) (dec_false fact477) (dec_false fact479) (dec_false fact480) (dec_false
    fact481) (dec_true fact483) (dec_false fact487) (dec_false fact489) (dec_false fact490)
    (dec_false fact491) (dec_false fact492) (dec_true fact493) (dec_false fact496) (dec_false
    fact498) (dec_false fact500) (dec_false fact502) (dec_false fact503) (dec_false fact504)
    (dec_false fact506) (dec_false fact507) (dec_false fact510) (dec_false fact512)

/-- Existence of the indicated topological profile. -/
theorem existsRow318 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532511
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IrregularLatticeBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)),
    inferInstance, realises318⟩
-- 111100000010010000010000000000: wedge(k-modified-hewitt-bernstein-tpd, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness326 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)))
    ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)))
    ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact514, fact515, fact516, fact517, fact518,
    fact519, fact520, fact521, fact522, fact523, fact524, fact526, fact528, fact529, fact530,
    fact531, fact534, fact535, fact536, fact537, fact538, fact539, fact540, fact541, fact542,
    fact543, fact544, fact545, fact546, fact547⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises326 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace))
    = (fun i ↦ (533519 : Nat).testBit i.val) :=
  Core.mk_realises 533519 (dec_true fact514) (dec_true fact515) (dec_true fact516) (dec_true
    fact517) (dec_false fact518) (dec_false fact519) (dec_false fact520) (dec_false fact521)
    (dec_false fact522) (dec_false fact523) (dec_true fact524) (dec_false fact526) (dec_false
    fact528) (dec_true fact529) (dec_false fact530) (dec_false fact531) (dec_false fact534)
    (dec_false fact535) (dec_false fact536) (dec_true fact537) (dec_false fact538) (dec_false
    fact539) (dec_false fact540) (dec_false fact541) (dec_false fact542) (dec_false fact543)
    (dec_false fact544) (dec_false fact545) (dec_false fact546) (dec_false fact547)

/-- Existence of the indicated topological profile. -/
theorem existsRow326 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533519
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises326⟩
-- 111110000010010000010000000000: wedge(irregular-lattice-bernstein-space, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness327 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLatticeBernsteinSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))))
    := ⟨fact549, fact550, fact551, fact552, fact553, fact554, fact555, fact556, fact557, fact558,
    fact559, fact562, fact564, fact565, fact566, fact567, fact569, fact570, fact572, fact573,
    fact574, fact575, fact576, fact577, fact578, fact579, fact580, fact581, fact582, fact583⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises327 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLatticeBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)) =
    (fun i ↦ (533535 : Nat).testBit i.val) :=
  Core.mk_realises 533535 (dec_true fact549) (dec_true fact550) (dec_true fact551) (dec_true
    fact552) (dec_true fact553) (dec_false fact554) (dec_false fact555) (dec_false fact556)
    (dec_false fact557) (dec_false fact558) (dec_true fact559) (dec_false fact562) (dec_false
    fact564) (dec_true fact565) (dec_false fact566) (dec_false fact567) (dec_false fact569)
    (dec_false fact570) (dec_false fact572) (dec_true fact573) (dec_false fact574) (dec_false
    fact575) (dec_false fact576) (dec_false fact577) (dec_false fact578) (dec_false fact579)
    (dec_false fact580) (dec_false fact581) (dec_false fact582) (dec_false fact583)

/-- Existence of the indicated topological profile. -/
theorem existsRow327 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533535
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLatticeBernsteinSpace)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises327⟩
-- 111111111010000011010000000000: knaster-balogh-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness350 : (T0Space TopologyByExample.Balogh.Bouquet) ∧ (T1Space
    TopologyByExample.Balogh.Bouquet) ∧ (T2Space TopologyByExample.Balogh.Bouquet) ∧ (T25Space
    TopologyByExample.Balogh.Bouquet) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Balogh.Bouquet) ∧ (RegularSpace TopologyByExample.Balogh.Bouquet) ∧
    (CompletelyRegularSpace TopologyByExample.Balogh.Bouquet) ∧ (NormalSpace
    TopologyByExample.Balogh.Bouquet) ∧ (CompletelyNormalSpace TopologyByExample.Balogh.Bouquet) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.Balogh.Bouquet)) ∧ (PreconnectedSpace
    TopologyByExample.Balogh.Bouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.Balogh.Bouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.Balogh.Bouquet) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.Balogh.Bouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Balogh.Bouquet))
    ∧ (¬(TopologyByExample.ScatteredSpace TopologyByExample.Balogh.Bouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Balogh.Bouquet)) ∧ (¬(CompactSpace TopologyByExample.Balogh.Bouquet)) ∧
    (¬(ParacompactSpace TopologyByExample.Balogh.Bouquet)) := ⟨fact134, fact131, fact130, fact585,
    fact584, fact586, fact155, fact143, fact142, fact148, fact152, fact158, fact163, fact165,
    fact167, fact169, fact151, fact150, fact157, fact587, fact175, fact177, fact179, fact181,
    fact161, fact184, fact186, fact146, fact191, fact193⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises350 : Core.studyRow (TopologyByExample.Balogh.Bouquet) = (fun i ↦ (722431 :
    Nat).testBit i.val) :=
  Core.mk_realises 722431 (dec_true fact134) (dec_true fact131) (dec_true fact130) (dec_true
    fact585) (dec_true fact584) (dec_true fact586) (dec_true fact155) (dec_true fact143) (dec_true
    fact142) (dec_false fact148) (dec_true fact152) (dec_false fact158) (dec_false fact163)
    (dec_false fact165) (dec_false fact167) (dec_false fact169) (dec_true fact151) (dec_true
    fact150) (dec_false fact157) (dec_true fact587) (dec_false fact175) (dec_false fact177)
    (dec_false fact179) (dec_false fact181) (dec_false fact161) (dec_false fact184) (dec_false
    fact186) (dec_false fact146) (dec_false fact191) (dec_false fact193)

/-- Existence of the indicated topological profile. -/
theorem existsRow350 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (722431
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Balogh.Bouquet), inferInstance, realises350⟩
-- 111100000010010000110000000000: wedge( hewitt-tpd-rudin-bernstein,
--   k-modified-hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness357 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) := ⟨fact588, fact589, fact590,
    fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact598, fact599, fact600,
    fact601, fact602, fact603, fact605, fact606, fact607, fact608, fact609, fact610, fact611,
    fact612, fact613, fact614, fact615, fact616, fact617, fact618⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises357 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) = (fun i ↦ (795663 : Nat).testBit i.val)
    :=
  Core.mk_realises 795663 (dec_true fact588) (dec_true fact589) (dec_true fact590) (dec_true
    fact591) (dec_false fact592) (dec_false fact593) (dec_false fact594) (dec_false fact595)
    (dec_false fact596) (dec_false fact597) (dec_true fact598) (dec_false fact599) (dec_false
    fact600) (dec_true fact601) (dec_false fact602) (dec_false fact603) (dec_false fact605)
    (dec_false fact606) (dec_true fact607) (dec_true fact608) (dec_false fact609) (dec_false
    fact610) (dec_false fact611) (dec_false fact612) (dec_false fact613) (dec_false fact614)
    (dec_false fact615) (dec_false fact616) (dec_false fact617) (dec_false fact618)

/-- Existence of the indicated topological profile. -/
theorem existsRow357 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (795663
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTPDRudinBernstein.Space)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)), inferInstance, realises357⟩
-- 111110000000000000011100000000: sum(irregular-lattice, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness377 : (T0Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(RegularSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompactSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)))) := ⟨fact619,
    fact620, fact621, fact622, fact623, fact624, fact625, fact626, fact627, fact628, fact630,
    fact631, fact632, fact633, fact634, fact635, fact636, fact637, fact638, fact639, fact640,
    fact641, fact642, fact643, fact644, fact645, fact646, fact647, fact648, fact649⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises377 : Core.studyRow ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (3670047 : Nat).testBit i.val) :=
  Core.mk_realises 3670047 (dec_true fact619) (dec_true fact620) (dec_true fact621) (dec_true
    fact622) (dec_true fact623) (dec_false fact624) (dec_false fact625) (dec_false fact626)
    (dec_false fact627) (dec_false fact628) (dec_false fact630) (dec_false fact631) (dec_false
    fact632) (dec_false fact633) (dec_false fact634) (dec_false fact635) (dec_false fact636)
    (dec_false fact637) (dec_false fact638) (dec_true fact639) (dec_true fact640) (dec_true
    fact641) (dec_false fact642) (dec_false fact643) (dec_false fact644) (dec_false fact645)
    (dec_false fact646) (dec_false fact647) (dec_false fact648) (dec_false fact649)

/-- Existence of the indicated topological profile. -/
theorem existsRow377 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (3670047 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises377⟩
-- 100000000010010000100001000000: wedge(khalimsky-omega-one, closed-extension(khalimsky-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness402 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) := ⟨fact653, fact656, fact658, fact660, fact662, fact664,
    fact666, fact671, fact675, fact677, fact680, fact681, fact683, fact686, fact687, fact689,
    fact692, fact693, fact694, fact696, fact698, fact700, fact702, fact704, fact706, fact708,
    fact710, fact715, fact717, fact720⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises402 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))) = (fun i ↦ (8659969 : Nat).testBit i.val) :=
  Core.mk_realises 8659969 (dec_true fact653) (dec_false fact656) (dec_false fact658) (dec_false
    fact660) (dec_false fact662) (dec_false fact664) (dec_false fact666) (dec_false fact671)
    (dec_false fact675) (dec_false fact677) (dec_true fact680) (dec_false fact681) (dec_false
    fact683) (dec_true fact686) (dec_false fact687) (dec_false fact689) (dec_false fact692)
    (dec_false fact693) (dec_true fact694) (dec_false fact696) (dec_false fact698) (dec_false
    fact700) (dec_false fact702) (dec_true fact704) (dec_false fact706) (dec_false fact708)
    (dec_false fact710) (dec_false fact715) (dec_false fact717) (dec_false fact720)

/-- Existence of the indicated topological profile. -/
theorem existsRow402 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8659969 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))), inferInstance,
    realises402⟩
-- 100000000011010000100001000000: wedge( open-extension( khalimsky-omega-one), closed-extension(
--   khalimsky-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness403 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))) := ⟨fact721, fact722,
    fact723, fact724, fact725, fact726, fact727, fact728, fact729, fact730, fact731, fact732,
    fact733, fact734, fact735, fact736, fact738, fact737, fact739, fact740, fact741, fact742,
    fact743, fact744, fact745, fact746, fact747, fact748, fact749, fact750⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises403 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))) = (fun i ↦ (8662017 :
    Nat).testBit i.val) :=
  Core.mk_realises 8662017 (dec_true fact721) (dec_false fact722) (dec_false fact723) (dec_false
    fact724) (dec_false fact725) (dec_false fact726) (dec_false fact727) (dec_false fact728)
    (dec_false fact729) (dec_false fact730) (dec_true fact731) (dec_true fact732) (dec_false
    fact733) (dec_true fact734) (dec_false fact735) (dec_false fact736) (dec_false fact738)
    (dec_false fact737) (dec_true fact739) (dec_false fact740) (dec_false fact741) (dec_false
    fact742) (dec_false fact743) (dec_true fact744) (dec_false fact745) (dec_false fact746)
    (dec_false fact747) (dec_false fact748) (dec_false fact749) (dec_false fact750)

/-- Existence of the indicated topological profile. -/
theorem existsRow403 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8662017 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))), inferInstance, realises403⟩
-- 100000000011011000100001000000: closed-extension(khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness405 : (T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine))))
    ∧ (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)))) := ⟨fact652, fact655,
    fact657, fact659, fact661, fact663, fact665, fact670, fact674, fact676, fact679, fact678,
    fact682, fact685, fact684, fact688, fact751, fact690, fact668, fact695, fact697, fact699,
    fact701, fact703, fact705, fact707, fact709, fact714, fact716, fact719⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises405 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.KhalimskyLine)) = (fun i ↦ (8678401 : Nat).testBit i.val) :=
  Core.mk_realises 8678401 (dec_true fact652) (dec_false fact655) (dec_false fact657) (dec_false
    fact659) (dec_false fact661) (dec_false fact663) (dec_false fact665) (dec_false fact670)
    (dec_false fact674) (dec_false fact676) (dec_true fact679) (dec_true fact678) (dec_false
    fact682) (dec_true fact685) (dec_true fact684) (dec_false fact688) (dec_false fact751)
    (dec_false fact690) (dec_true fact668) (dec_false fact695) (dec_false fact697) (dec_false
    fact699) (dec_false fact701) (dec_true fact703) (dec_false fact705) (dec_false fact707)
    (dec_false fact709) (dec_false fact714) (dec_false fact716) (dec_false fact719)

/-- Existence of the indicated topological profile. -/
theorem existsRow405 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8678401 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.KhalimskyLine)), inferInstance,
    realises405⟩
-- 000000000000000000000000000100: indiscrete-loop-blowup(irregular-lattice)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness425 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice))))
    ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)))) := ⟨fact753, fact754, fact755, fact756, fact757,
    fact758, fact759, fact760, fact761, fact762, fact765, fact767, fact769, fact770, fact771,
    fact772, fact773, fact774, fact775, fact776, fact777, fact778, fact779, fact780, fact783,
    fact784, fact785, fact786, fact787, fact788⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises425 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IrregularLattice)) = (fun i ↦ (134217728 : Nat).testBit i.val) :=
  Core.mk_realises 134217728 (dec_false fact753) (dec_false fact754) (dec_false fact755) (dec_false
    fact756) (dec_false fact757) (dec_false fact758) (dec_false fact759) (dec_false fact760)
    (dec_false fact761) (dec_false fact762) (dec_false fact765) (dec_false fact767) (dec_false
    fact769) (dec_false fact770) (dec_false fact771) (dec_false fact772) (dec_false fact773)
    (dec_false fact774) (dec_false fact775) (dec_false fact776) (dec_false fact777) (dec_false
    fact778) (dec_false fact779) (dec_false fact780) (dec_false fact783) (dec_false fact784)
    (dec_false fact785) (dec_true fact786) (dec_false fact787) (dec_false fact788)

/-- Existence of the indicated topological profile. -/
theorem existsRow425 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217728 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IrregularLattice)), inferInstance,
    realises425⟩
-- 111110000000000000000000000100: sum(irregular-lattice, uniform-cone(irregular-lattice))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness430 : (T0Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧ (T1Space
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (T2Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧ (T25Space
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(RegularSpace ((TopologyByExample.IrregularLattice)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧ (¬(NormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompactSpace ((TopologyByExample.IrregularLattice)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) := ⟨fact790, fact792, fact794, fact796, fact798,
    fact799, fact800, fact801, fact802, fact803, fact805, fact806, fact807, fact808, fact809,
    fact810, fact811, fact817, fact818, fact816, fact823, fact825, fact826, fact828, fact829,
    fact830, fact831, fact833, fact834, fact835⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises430 : Core.studyRow ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) = (fun i ↦ (134217759 :
    Nat).testBit i.val) :=
  Core.mk_realises 134217759 (dec_true fact790) (dec_true fact792) (dec_true fact794) (dec_true
    fact796) (dec_true fact798) (dec_false fact799) (dec_false fact800) (dec_false fact801)
    (dec_false fact802) (dec_false fact803) (dec_false fact805) (dec_false fact806) (dec_false
    fact807) (dec_false fact808) (dec_false fact809) (dec_false fact810) (dec_false fact811)
    (dec_false fact817) (dec_false fact818) (dec_false fact816) (dec_false fact823) (dec_false
    fact825) (dec_false fact826) (dec_false fact828) (dec_false fact829) (dec_false fact830)
    (dec_false fact831) (dec_true fact833) (dec_false fact834) (dec_false fact835)

/-- Existence of the indicated topological profile. -/
theorem existsRow430 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217759 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))), inferInstance, realises430⟩
-- 000000000010000000000000000100: indiscrete-loop-blowup(pathless-cone(irregular-lattice))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness446 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) := ⟨fact836, fact837, fact838, fact839, fact840,
    fact841, fact842, fact843, fact844, fact845, fact846, fact847, fact848, fact849, fact850,
    fact851, fact852, fact853, fact854, fact855, fact856, fact857, fact858, fact859, fact861,
    fact862, fact863, fact865, fact866, fact867⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises446 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))) = (fun i ↦ (134218752 :
    Nat).testBit i.val) :=
  Core.mk_realises 134218752 (dec_false fact836) (dec_false fact837) (dec_false fact838) (dec_false
    fact839) (dec_false fact840) (dec_false fact841) (dec_false fact842) (dec_false fact843)
    (dec_false fact844) (dec_false fact845) (dec_true fact846) (dec_false fact847) (dec_false
    fact848) (dec_false fact849) (dec_false fact850) (dec_false fact851) (dec_false fact852)
    (dec_false fact853) (dec_false fact854) (dec_false fact855) (dec_false fact856) (dec_false
    fact857) (dec_false fact858) (dec_false fact859) (dec_false fact861) (dec_false fact862)
    (dec_false fact863) (dec_true fact865) (dec_false fact866) (dec_false fact867)

/-- Existence of the indicated topological profile. -/
theorem existsRow446 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218752 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))), inferInstance, realises446⟩
-- 000000011010000000000000000100: wedge( sierpinski-space, indiscrete-loop-blowup(
--   knaster-bing-h-bouquet))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness461 : (¬(T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))))) :=
    ⟨fact870, fact872, fact874, fact876, fact878, fact879, fact880, fact882, fact884, fact885,
    fact887, fact889, fact891, fact893, fact895, fact897, fact903, fact905, fact907, fact909,
    fact911, fact913, fact915, fact917, fact921, fact924, fact926, fact928, fact930, fact931⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises461 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))) = (fun i ↦
    (134219136 : Nat).testBit i.val) :=
  Core.mk_realises 134219136 (dec_false fact870) (dec_false fact872) (dec_false fact874) (dec_false
    fact876) (dec_false fact878) (dec_false fact879) (dec_false fact880) (dec_true fact882)
    (dec_true fact884) (dec_false fact885) (dec_true fact887) (dec_false fact889) (dec_false
    fact891) (dec_false fact893) (dec_false fact895) (dec_false fact897) (dec_false fact903)
    (dec_false fact905) (dec_false fact907) (dec_false fact909) (dec_false fact911) (dec_false
    fact913) (dec_false fact915) (dec_false fact917) (dec_false fact921) (dec_false fact924)
    (dec_false fact926) (dec_true fact928) (dec_false fact930) (dec_false fact931)

/-- Existence of the indicated topological profile. -/
theorem existsRow461 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219136 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))), inferInstance, realises461⟩
-- 100000011010000000000000000100: wedge(right-order-naturals, knaster-bing-h-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness462 : (T0Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterBingHBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)))) := ⟨fact932, fact933, fact934, fact935, fact936,
    fact937, fact938, fact939, fact940, fact941, fact942, fact943, fact944, fact945, fact946,
    fact947, fact949, fact950, fact951, fact952, fact953, fact954, fact955, fact956, fact957,
    fact958, fact959, fact960, fact961, fact962⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises462 : Core.studyRow (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)) = (fun i ↦ (134219137 : Nat).testBit i.val) :=
  Core.mk_realises 134219137 (dec_true fact932) (dec_false fact933) (dec_false fact934) (dec_false
    fact935) (dec_false fact936) (dec_false fact937) (dec_false fact938) (dec_true fact939)
    (dec_true fact940) (dec_false fact941) (dec_true fact942) (dec_false fact943) (dec_false
    fact944) (dec_false fact945) (dec_false fact946) (dec_false fact947) (dec_false fact949)
    (dec_false fact950) (dec_false fact951) (dec_false fact952) (dec_false fact953) (dec_false
    fact954) (dec_false fact955) (dec_false fact956) (dec_false fact957) (dec_false fact958)
    (dec_false fact959) (dec_true fact960) (dec_false fact961) (dec_false fact962)

/-- Existence of the indicated topological profile. -/
theorem existsRow462 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219137 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterBingHBouquet)), inferInstance, realises462⟩
-- 000001111110000000000000000100: indiscrete-loop-blowup(knaster-bing-h-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness465 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)))) := ⟨fact869,
    fact871, fact873, fact875, fact877, fact963, fact964, fact881, fact883, fact965, fact886,
    fact888, fact890, fact892, fact894, fact896, fact966, fact967, fact906, fact908, fact910,
    fact912, fact914, fact916, fact920, fact923, fact925, fact927, fact929, fact922⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises465 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterBingHBouquet)) = (fun i ↦ (134219744 : Nat).testBit i.val) :=
  Core.mk_realises 134219744 (dec_false fact869) (dec_false fact871) (dec_false fact873) (dec_false
    fact875) (dec_false fact877) (dec_true fact963) (dec_true fact964) (dec_true fact881) (dec_true
    fact883) (dec_true fact965) (dec_true fact886) (dec_false fact888) (dec_false fact890)
    (dec_false fact892) (dec_false fact894) (dec_false fact896) (dec_false fact966) (dec_false
    fact967) (dec_false fact906) (dec_false fact908) (dec_false fact910) (dec_false fact912)
    (dec_false fact914) (dec_false fact916) (dec_false fact920) (dec_false fact923) (dec_false
    fact925) (dec_true fact927) (dec_false fact929) (dec_false fact922)

/-- Existence of the indicated topological profile. -/
theorem existsRow465 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134219744 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterBingHBouquet)), inferInstance,
    realises465⟩
-- 000000000011000000000000000100: indiscrete-tail-blowup(uniform-cone(irregular-lattice))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness467 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) := ⟨fact969, fact970, fact973, fact974, fact975,
    fact977, fact979, fact981, fact983, fact985, fact986, fact971, fact972, fact988, fact990,
    fact991, fact992, fact993, fact994, fact995, fact996, fact997, fact998, fact999, fact1002,
    fact1003, fact1004, fact1005, fact1007, fact1009⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises467 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) = (fun i ↦ (134220800 :
    Nat).testBit i.val) :=
  Core.mk_realises 134220800 (dec_false fact969) (dec_false fact970) (dec_false fact973) (dec_false
    fact974) (dec_false fact975) (dec_false fact977) (dec_false fact979) (dec_false fact981)
    (dec_false fact983) (dec_false fact985) (dec_true fact986) (dec_true fact971) (dec_false
    fact972) (dec_false fact988) (dec_false fact990) (dec_false fact991) (dec_false fact992)
    (dec_false fact993) (dec_false fact994) (dec_false fact995) (dec_false fact996) (dec_false
    fact997) (dec_false fact998) (dec_false fact999) (dec_false fact1002) (dec_false fact1003)
    (dec_false fact1004) (dec_true fact1005) (dec_false fact1007) (dec_false fact1009)

/-- Existence of the indicated topological profile. -/
theorem existsRow467 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220800 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))), inferInstance, realises467⟩
-- 000000000011100000000000000100: indiscrete-loop-blowup(uniform-cone(irregular-lattice))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness479 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))))) := ⟨fact1010, fact1011, fact1012, fact1013, fact1014,
    fact1015, fact1016, fact1017, fact1018, fact1019, fact1020, fact1021, fact1023, fact1024,
    fact1025, fact1026, fact1027, fact1028, fact1029, fact1030, fact1031, fact1032, fact1033,
    fact1034, fact1036, fact1037, fact1038, fact1039, fact1040, fact1041⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises479 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) = (fun i ↦ (134224896 :
    Nat).testBit i.val) :=
  Core.mk_realises 134224896 (dec_false fact1010) (dec_false fact1011) (dec_false fact1012)
    (dec_false fact1013) (dec_false fact1014) (dec_false fact1015) (dec_false fact1016) (dec_false
    fact1017) (dec_false fact1018) (dec_false fact1019) (dec_true fact1020) (dec_true fact1021)
    (dec_true fact1023) (dec_false fact1024) (dec_false fact1025) (dec_false fact1026) (dec_false
    fact1027) (dec_false fact1028) (dec_false fact1029) (dec_false fact1030) (dec_false fact1031)
    (dec_false fact1032) (dec_false fact1033) (dec_false fact1034) (dec_false fact1036) (dec_false
    fact1037) (dec_false fact1038) (dec_true fact1039) (dec_false fact1040) (dec_false fact1041)

/-- Existence of the indicated topological profile. -/
theorem existsRow479 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224896 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))), inferInstance, realises479⟩
-- 111110000011100000000000000100: uniform-cone(irregular-lattice)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness484 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)))) := ⟨fact789, fact791,
    fact793, fact795, fact797, fact976, fact978, fact980, fact982, fact984, fact819, fact812,
    fact1022, fact987, fact989, fact1042, fact813, fact1043, fact1044, fact815, fact822, fact824,
    fact1045, fact827, fact821, fact820, fact1046, fact832, fact1006, fact1008⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises484 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLattice)) = (fun i ↦ (134224927 : Nat).testBit i.val) :=
  Core.mk_realises 134224927 (dec_true fact789) (dec_true fact791) (dec_true fact793) (dec_true
    fact795) (dec_true fact797) (dec_false fact976) (dec_false fact978) (dec_false fact980)
    (dec_false fact982) (dec_false fact984) (dec_true fact819) (dec_true fact812) (dec_true
    fact1022) (dec_false fact987) (dec_false fact989) (dec_false fact1042) (dec_false fact813)
    (dec_false fact1043) (dec_false fact1044) (dec_false fact815) (dec_false fact822) (dec_false
    fact824) (dec_false fact1045) (dec_false fact827) (dec_false fact821) (dec_false fact820)
    (dec_false fact1046) (dec_true fact832) (dec_false fact1006) (dec_false fact1008)

/-- Existence of the indicated topological profile. -/
theorem existsRow484 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224927 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.IrregularLattice)), inferInstance, realises484⟩
-- 000000000000010000000000000100: sum(kirch-space, indiscrete-loop-blowup(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness500 : (¬(T0Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧ (¬(T1Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))))) := ⟨fact1048, fact1050, fact1052, fact1054, fact1056,
    fact1058, fact1060, fact1062, fact1064, fact1066, fact1069, fact1070, fact1071, fact1073,
    fact1075, fact1077, fact1078, fact1079, fact1080, fact1082, fact1084, fact1086, fact1088,
    fact1090, fact1094, fact1096, fact1098, fact1100, fact1102, fact1104⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises500 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))) = (fun i ↦ (134225920
    : Nat).testBit i.val) :=
  Core.mk_realises 134225920 (dec_false fact1048) (dec_false fact1050) (dec_false fact1052)
    (dec_false fact1054) (dec_false fact1056) (dec_false fact1058) (dec_false fact1060) (dec_false
    fact1062) (dec_false fact1064) (dec_false fact1066) (dec_false fact1069) (dec_false fact1070)
    (dec_false fact1071) (dec_true fact1073) (dec_false fact1075) (dec_false fact1077) (dec_false
    fact1078) (dec_false fact1079) (dec_false fact1080) (dec_false fact1082) (dec_false fact1084)
    (dec_false fact1086) (dec_false fact1088) (dec_false fact1090) (dec_false fact1094) (dec_false
    fact1096) (dec_false fact1098) (dec_true fact1100) (dec_false fact1102) (dec_false fact1104)

/-- Existence of the indicated topological profile. -/
theorem existsRow500 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225920 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))), inferInstance, realises500⟩
-- 100000000000010000000000000100: sum(khalimsky-line, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness501 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)))) := ⟨fact1105, fact1106,
    fact1107, fact1108, fact1109, fact1110, fact1111, fact1112, fact1113, fact1114, fact1115,
    fact1116, fact1117, fact1118, fact1119, fact1120, fact1121, fact1122, fact1123, fact1124,
    fact1125, fact1126, fact1127, fact1128, fact1129, fact1130, fact1131, fact1132, fact1133,
    fact1134⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises501 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KirchSpace)) = (fun i ↦ (134225921 : Nat).testBit i.val) :=
  Core.mk_realises 134225921 (dec_true fact1105) (dec_false fact1106) (dec_false fact1107)
    (dec_false fact1108) (dec_false fact1109) (dec_false fact1110) (dec_false fact1111) (dec_false
    fact1112) (dec_false fact1113) (dec_false fact1114) (dec_false fact1115) (dec_false fact1116)
    (dec_false fact1117) (dec_true fact1118) (dec_false fact1119) (dec_false fact1120) (dec_false
    fact1121) (dec_false fact1122) (dec_false fact1123) (dec_false fact1124) (dec_false fact1125)
    (dec_false fact1126) (dec_false fact1127) (dec_false fact1128) (dec_false fact1129) (dec_false
    fact1130) (dec_false fact1131) (dec_true fact1132) (dec_false fact1133) (dec_false fact1134)

/-- Existence of the indicated topological profile. -/
theorem existsRow501 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225921 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KirchSpace)), inferInstance, realises501⟩
-- 111000000000010000000000000100: sum(kirch-space, uniform-cone(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness503 : (T0Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (T1Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (T2Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) := ⟨fact1136, fact1138,
    fact1140, fact1141, fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1149,
    fact1150, fact1151, fact1152, fact1153, fact1154, fact1155, fact1157, fact1158, fact1156,
    fact1159, fact1160, fact1161, fact1162, fact1163, fact1164, fact1165, fact1167, fact1168,
    fact1169⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises503 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) = (fun i ↦ (134225927 :
    Nat).testBit i.val) :=
  Core.mk_realises 134225927 (dec_true fact1136) (dec_true fact1138) (dec_true fact1140) (dec_false
    fact1141) (dec_false fact1142) (dec_false fact1143) (dec_false fact1144) (dec_false fact1145)
    (dec_false fact1146) (dec_false fact1147) (dec_false fact1149) (dec_false fact1150) (dec_false
    fact1151) (dec_true fact1152) (dec_false fact1153) (dec_false fact1154) (dec_false fact1155)
    (dec_false fact1157) (dec_false fact1158) (dec_false fact1156) (dec_false fact1159) (dec_false
    fact1160) (dec_false fact1161) (dec_false fact1162) (dec_false fact1163) (dec_false fact1164)
    (dec_false fact1165) (dec_true fact1167) (dec_false fact1168) (dec_false fact1169)

/-- Existence of the indicated topological profile. -/
theorem existsRow503 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225927 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))), inferInstance, realises503⟩
-- 000000000010010000000000000100: indiscrete-loop-blowup(kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness521 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)))) := ⟨fact1047, fact1049, fact1051, fact1053, fact1055,
    fact1057, fact1059, fact1061, fact1063, fact1065, fact1170, fact1171, fact1172, fact1072,
    fact1074, fact1076, fact1173, fact1174, fact1175, fact1081, fact1083, fact1085, fact1087,
    fact1089, fact1093, fact1095, fact1097, fact1099, fact1101, fact1103⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises521 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KirchSpace)) = (fun i ↦ (134226944 : Nat).testBit i.val) :=
  Core.mk_realises 134226944 (dec_false fact1047) (dec_false fact1049) (dec_false fact1051)
    (dec_false fact1053) (dec_false fact1055) (dec_false fact1057) (dec_false fact1059) (dec_false
    fact1061) (dec_false fact1063) (dec_false fact1065) (dec_true fact1170) (dec_false fact1171)
    (dec_false fact1172) (dec_true fact1072) (dec_false fact1074) (dec_false fact1076) (dec_false
    fact1173) (dec_false fact1174) (dec_false fact1175) (dec_false fact1081) (dec_false fact1083)
    (dec_false fact1085) (dec_false fact1087) (dec_false fact1089) (dec_false fact1093) (dec_false
    fact1095) (dec_false fact1097) (dec_true fact1099) (dec_false fact1101) (dec_false fact1103)

/-- Existence of the indicated topological profile. -/
theorem existsRow521 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226944 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KirchSpace)), inferInstance,
    realises521⟩
-- 100000000010010000000000000100: wedge(kirch-space, uniform-cone(khalimsky-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness522 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) := ⟨fact1178, fact1180,
    fact1182, fact1183, fact1184, fact1185, fact1186, fact1187, fact1188, fact1189, fact1192,
    fact1193, fact1194, fact1196, fact1197, fact1198, fact1201, fact1202, fact1200, fact1204,
    fact1205, fact1206, fact1207, fact1208, fact1209, fact1210, fact1211, fact1213, fact1214,
    fact1215⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises522 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))) = (fun i ↦ (134226945 : Nat).testBit i.val) :=
  Core.mk_realises 134226945 (dec_true fact1178) (dec_false fact1180) (dec_false fact1182)
    (dec_false fact1183) (dec_false fact1184) (dec_false fact1185) (dec_false fact1186) (dec_false
    fact1187) (dec_false fact1188) (dec_false fact1189) (dec_true fact1192) (dec_false fact1193)
    (dec_false fact1194) (dec_true fact1196) (dec_false fact1197) (dec_false fact1198) (dec_false
    fact1201) (dec_false fact1202) (dec_false fact1200) (dec_false fact1204) (dec_false fact1205)
    (dec_false fact1206) (dec_false fact1207) (dec_false fact1208) (dec_false fact1209) (dec_false
    fact1210) (dec_false fact1211) (dec_true fact1213) (dec_false fact1214) (dec_false fact1215)

/-- Existence of the indicated topological profile. -/
theorem existsRow522 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226945 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))), inferInstance, realises522⟩
-- 111000000010010000000000000100: wedge(kirch-space, uniform-cone(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness524 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) := ⟨fact1217, fact1218,
    fact1219, fact1220, fact1221, fact1222, fact1223, fact1224, fact1225, fact1226, fact1227,
    fact1228, fact1229, fact1230, fact1231, fact1232, fact1234, fact1235, fact1236, fact1233,
    fact1237, fact1238, fact1239, fact1240, fact1241, fact1242, fact1243, fact1244, fact1245,
    fact1246⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises524 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))
    = (fun i ↦ (134226951 : Nat).testBit i.val) :=
  Core.mk_realises 134226951 (dec_true fact1217) (dec_true fact1218) (dec_true fact1219) (dec_false
    fact1220) (dec_false fact1221) (dec_false fact1222) (dec_false fact1223) (dec_false fact1224)
    (dec_false fact1225) (dec_false fact1226) (dec_true fact1227) (dec_false fact1228) (dec_false
    fact1229) (dec_true fact1230) (dec_false fact1231) (dec_false fact1232) (dec_false fact1234)
    (dec_false fact1235) (dec_false fact1236) (dec_false fact1233) (dec_false fact1237) (dec_false
    fact1238) (dec_false fact1239) (dec_false fact1240) (dec_false fact1241) (dec_false fact1242)
    (dec_false fact1243) (dec_true fact1244) (dec_false fact1245) (dec_false fact1246)

/-- Existence of the indicated topological profile. -/
theorem existsRow524 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226951 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))), inferInstance, realises524⟩
-- 000000000011010000000000000100: indiscrete-tail-blowup(uniform-cone(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness542 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) := ⟨fact1247, fact1248, fact1251, fact1252, fact1253,
    fact1255, fact1257, fact1258, fact1259, fact1261, fact1262, fact1249, fact1250, fact1263,
    fact1264, fact1265, fact1266, fact1267, fact1268, fact1269, fact1270, fact1271, fact1272,
    fact1273, fact1276, fact1277, fact1278, fact1279, fact1281, fact1283⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises542 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) = (fun i ↦ (134228992 :
    Nat).testBit i.val) :=
  Core.mk_realises 134228992 (dec_false fact1247) (dec_false fact1248) (dec_false fact1251)
    (dec_false fact1252) (dec_false fact1253) (dec_false fact1255) (dec_false fact1257) (dec_false
    fact1258) (dec_false fact1259) (dec_false fact1261) (dec_true fact1262) (dec_true fact1249)
    (dec_false fact1250) (dec_true fact1263) (dec_false fact1264) (dec_false fact1265) (dec_false
    fact1266) (dec_false fact1267) (dec_false fact1268) (dec_false fact1269) (dec_false fact1270)
    (dec_false fact1271) (dec_false fact1272) (dec_false fact1273) (dec_false fact1276) (dec_false
    fact1277) (dec_false fact1278) (dec_true fact1279) (dec_false fact1281) (dec_false fact1283)

/-- Existence of the indicated topological profile. -/
theorem existsRow542 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134228992 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))), inferInstance, realises542⟩
-- 100000010011010000000000000100: wedge(long-line, open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness548 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) := ⟨fact1284, fact1285,
    fact1286, fact1287, fact1288, fact1289, fact1290, fact1291, fact1292, fact1293, fact1294,
    fact1295, fact1296, fact1297, fact1298, fact1299, fact1302, fact1303, fact1304, fact1305,
    fact1306, fact1307, fact1308, fact1309, fact1310, fact1311, fact1312, fact1313, fact1314,
    fact1315⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises548 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))
    = (fun i ↦ (134229121 : Nat).testBit i.val) :=
  Core.mk_realises 134229121 (dec_true fact1284) (dec_false fact1285) (dec_false fact1286)
    (dec_false fact1287) (dec_false fact1288) (dec_false fact1289) (dec_false fact1290) (dec_true
    fact1291) (dec_false fact1292) (dec_false fact1293) (dec_true fact1294) (dec_true fact1295)
    (dec_false fact1296) (dec_true fact1297) (dec_false fact1298) (dec_false fact1299) (dec_false
    fact1302) (dec_false fact1303) (dec_false fact1304) (dec_false fact1305) (dec_false fact1306)
    (dec_false fact1307) (dec_false fact1308) (dec_false fact1309) (dec_false fact1310) (dec_false
    fact1311) (dec_false fact1312) (dec_true fact1313) (dec_false fact1314) (dec_false fact1315)

/-- Existence of the indicated topological profile. -/
theorem existsRow548 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229121 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))), inferInstance, realises548⟩
-- 000000000011110000000000000100: indiscrete-loop-blowup(uniform-cone(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness554 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))))) := ⟨fact1316, fact1317, fact1318, fact1319, fact1320,
    fact1321, fact1322, fact1323, fact1324, fact1325, fact1326, fact1327, fact1328, fact1329,
    fact1330, fact1331, fact1332, fact1333, fact1334, fact1335, fact1336, fact1337, fact1338,
    fact1339, fact1341, fact1342, fact1343, fact1344, fact1345, fact1346⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises554 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) = (fun i ↦ (134233088 :
    Nat).testBit i.val) :=
  Core.mk_realises 134233088 (dec_false fact1316) (dec_false fact1317) (dec_false fact1318)
    (dec_false fact1319) (dec_false fact1320) (dec_false fact1321) (dec_false fact1322) (dec_false
    fact1323) (dec_false fact1324) (dec_false fact1325) (dec_true fact1326) (dec_true fact1327)
    (dec_true fact1328) (dec_true fact1329) (dec_false fact1330) (dec_false fact1331) (dec_false
    fact1332) (dec_false fact1333) (dec_false fact1334) (dec_false fact1335) (dec_false fact1336)
    (dec_false fact1337) (dec_false fact1338) (dec_false fact1339) (dec_false fact1341) (dec_false
    fact1342) (dec_false fact1343) (dec_true fact1344) (dec_false fact1345) (dec_false fact1346)

/-- Existence of the indicated topological profile. -/
theorem existsRow554 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233088 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))), inferInstance, realises554⟩
-- 111000000011110000000000000100: uniform-cone(kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness557 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) ∧
    (T1Space (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) ∧ (T2Space
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))) ∧ (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KirchSpace)))) := ⟨fact1135, fact1137,
    fact1139, fact1347, fact1348, fact1254, fact1256, Shared00.fact1042, Shared00.fact1029,
    fact1260, Shared00.fact1031, Shared00.fact1030, Shared00.fact1018, Shared00.fact1033,
    Shared00.fact1041, fact1349, Shared00.fact1020, fact1350, Shared00.fact1043, Shared00.fact1045,
    fact1353, fact1354, fact1355, fact1356, fact1352, fact1351, fact1357, fact1166, fact1280,
    fact1282⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises557 : Core.studyRow (TopologyByExample.UniformCone (TopologyByExample.KirchSpace))
    = (fun i ↦ (134233095 : Nat).testBit i.val) :=
  Core.mk_realises 134233095 (dec_true fact1135) (dec_true fact1137) (dec_true fact1139) (dec_false
    fact1347) (dec_false fact1348) (dec_false fact1254) (dec_false fact1256) (dec_false
    Shared00.fact1042) (dec_false Shared00.fact1029) (dec_false fact1260) (dec_true
    Shared00.fact1031) (dec_true Shared00.fact1030) (dec_true Shared00.fact1018) (dec_true
    Shared00.fact1033) (dec_false Shared00.fact1041) (dec_false fact1349) (dec_false
    Shared00.fact1020) (dec_false fact1350) (dec_false Shared00.fact1043) (dec_false
    Shared00.fact1045) (dec_false fact1353) (dec_false fact1354) (dec_false fact1355) (dec_false
    fact1356) (dec_false fact1352) (dec_false fact1351) (dec_false fact1357) (dec_true fact1166)
    (dec_false fact1280) (dec_false fact1282)

/-- Existence of the indicated topological profile. -/
theorem existsRow557 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233095 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KirchSpace)), inferInstance, realises557⟩
-- 111100000011110000000000000100: uniform-cone(k-modified-hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness558 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T1Space
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (T2Space (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))
    ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) := ⟨fact1358, fact1359, fact1360,
    fact1361, fact1362, fact1363, fact1364, fact1365, fact1366, fact1367, fact1369, fact1368,
    fact1370, fact1371, fact1372, fact1373, fact1374, fact1375, fact1376, fact1378, fact1381,
    fact1382, fact1383, fact1384, fact1380, fact1379, fact1385, fact1387, fact1388, fact1389⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises558 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) = (fun i ↦ (134233103 : Nat).testBit
    i.val) :=
  Core.mk_realises 134233103 (dec_true fact1358) (dec_true fact1359) (dec_true fact1360) (dec_true
    fact1361) (dec_false fact1362) (dec_false fact1363) (dec_false fact1364) (dec_false fact1365)
    (dec_false fact1366) (dec_false fact1367) (dec_true fact1369) (dec_true fact1368) (dec_true
    fact1370) (dec_true fact1371) (dec_false fact1372) (dec_false fact1373) (dec_false fact1374)
    (dec_false fact1375) (dec_false fact1376) (dec_false fact1378) (dec_false fact1381) (dec_false
    fact1382) (dec_false fact1383) (dec_false fact1384) (dec_false fact1380) (dec_false fact1379)
    (dec_false fact1385) (dec_true fact1387) (dec_false fact1388) (dec_false fact1389)

/-- Existence of the indicated topological profile. -/
theorem existsRow558 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233103 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittBernsteinTPD.Space)),
    inferInstance, realises558⟩
-- 111110000011110000000000000100: uniform-cone(irregular-lattice-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness559 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) := ⟨fact1390, fact1391, fact1392,
    fact1393, fact1394, fact1395, fact1396, fact1397, fact1398, fact1399, fact1401, fact1400,
    fact1402, fact1403, fact1404, fact1405, fact1406, fact1407, fact1408, fact1410, fact1413,
    fact1414, fact1415, fact1416, fact1412, fact1411, fact1417, fact1419, fact1420, fact1421⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises559 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.IrregularLatticeBernsteinSpace)) = (fun i ↦ (134233119 : Nat).testBit i.val)
    :=
  Core.mk_realises 134233119 (dec_true fact1390) (dec_true fact1391) (dec_true fact1392) (dec_true
    fact1393) (dec_true fact1394) (dec_false fact1395) (dec_false fact1396) (dec_false fact1397)
    (dec_false fact1398) (dec_false fact1399) (dec_true fact1401) (dec_true fact1400) (dec_true
    fact1402) (dec_true fact1403) (dec_false fact1404) (dec_false fact1405) (dec_false fact1406)
    (dec_false fact1407) (dec_false fact1408) (dec_false fact1410) (dec_false fact1413) (dec_false
    fact1414) (dec_false fact1415) (dec_false fact1416) (dec_false fact1412) (dec_false fact1411)
    (dec_false fact1417) (dec_true fact1419) (dec_false fact1420) (dec_false fact1421)

/-- Existence of the indicated topological profile. -/
theorem existsRow559 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233119 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.IrregularLatticeBernsteinSpace)),
    inferInstance, realises559⟩
-- 111100000000011100000000000100: sum(k-modified-hewitt-corkscrew, continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness615 : (T0Space ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T1Space
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (T2Space ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (T25Space
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(RegularSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(NormalSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space)
    ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space)
    ⊕ (TopologyByExample.ContinuumCube))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube))) ∧
    (¬(CompactSpace ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)))) :=
    ⟨fact1422, fact1423, fact1424, fact1425, fact1426, fact1427, fact1428, fact1429, fact1430,
    fact1431, fact1434, fact1435, fact1436, fact1437, fact1438, fact1439, fact1440, fact1442,
    fact1443, fact1441, fact1444, fact1445, fact1446, fact1447, fact1448, fact1449, fact1450,
    fact1452, fact1453, fact1454⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises615 : Core.studyRow ((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (134275087 : Nat).testBit i.val) :=
  Core.mk_realises 134275087 (dec_true fact1422) (dec_true fact1423) (dec_true fact1424) (dec_true
    fact1425) (dec_false fact1426) (dec_false fact1427) (dec_false fact1428) (dec_false fact1429)
    (dec_false fact1430) (dec_false fact1431) (dec_false fact1434) (dec_false fact1435) (dec_false
    fact1436) (dec_true fact1437) (dec_true fact1438) (dec_true fact1439) (dec_false fact1440)
    (dec_false fact1442) (dec_false fact1443) (dec_false fact1441) (dec_false fact1444) (dec_false
    fact1445) (dec_false fact1446) (dec_false fact1447) (dec_false fact1448) (dec_false fact1449)
    (dec_false fact1450) (dec_true fact1452) (dec_false fact1453) (dec_false fact1454)

/-- Existence of the indicated topological profile. -/
theorem existsRow615 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275087 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KModifiedHewittCorkscrew.Space) ⊕ (TopologyByExample.ContinuumCube)),
    inferInstance, realises615⟩
-- 111100000011111100000000000100: uniform-cone(k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness639 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨fact1455, fact1456, fact1457,
    fact1458, fact1459, fact1460, fact1461, fact1462, fact1463, fact1464, fact1466, fact1465,
    fact1467, fact1468, fact1469, fact1470, fact1471, fact1472, fact1473, fact1476, fact1477,
    fact1478, fact1479, fact1480, fact1475, fact1474, fact1481, fact1482, fact1483, fact1484⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises639 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) = (fun i ↦ (134282255 : Nat).testBit i.val)
    :=
  Core.mk_realises 134282255 (dec_true fact1455) (dec_true fact1456) (dec_true fact1457) (dec_true
    fact1458) (dec_false fact1459) (dec_false fact1460) (dec_false fact1461) (dec_false fact1462)
    (dec_false fact1463) (dec_false fact1464) (dec_true fact1466) (dec_true fact1465) (dec_true
    fact1467) (dec_true fact1468) (dec_true fact1469) (dec_true fact1470) (dec_false fact1471)
    (dec_false fact1472) (dec_false fact1473) (dec_false fact1476) (dec_false fact1477) (dec_false
    fact1478) (dec_false fact1479) (dec_false fact1480) (dec_false fact1475) (dec_false fact1474)
    (dec_false fact1481) (dec_true fact1482) (dec_false fact1483) (dec_false fact1484)

/-- Existence of the indicated topological profile. -/
theorem existsRow639 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282255 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KModifiedHewittCorkscrew.Space)),
    inferInstance, realises639⟩
-- 000000010011111100000000000100: wedge(long-line, open-extension(interlocking-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness646 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) := ⟨fact1485,
    fact1486, fact1487, fact1488, fact1489, fact1490, fact1491, fact1492, fact1493, fact1494,
    fact1495, fact1496, fact1497, fact1498, fact1499, fact1500, fact1501, fact1502, fact1503,
    fact1504, fact1505, fact1506, fact1507, fact1508, fact1509, fact1510, fact1511, fact1512,
    fact1513, fact1514⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises646 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) = (fun i ↦ (134282368 : Nat).testBit i.val) :=
  Core.mk_realises 134282368 (dec_false fact1485) (dec_false fact1486) (dec_false fact1487)
    (dec_false fact1488) (dec_false fact1489) (dec_false fact1490) (dec_false fact1491) (dec_true
    fact1492) (dec_false fact1493) (dec_false fact1494) (dec_true fact1495) (dec_true fact1496)
    (dec_true fact1497) (dec_true fact1498) (dec_true fact1499) (dec_true fact1500) (dec_false
    fact1501) (dec_false fact1502) (dec_false fact1503) (dec_false fact1504) (dec_false fact1505)
    (dec_false fact1506) (dec_false fact1507) (dec_false fact1508) (dec_false fact1509) (dec_false
    fact1510) (dec_false fact1511) (dec_true fact1512) (dec_false fact1513) (dec_false fact1514)

/-- Existence of the indicated topological profile. -/
theorem existsRow646 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282368 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))), inferInstance,
    realises646⟩
-- 000000000011100000100000000100: product(integer-broom, interlocking-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness674 : (¬(T0Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T25Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(RegularSpace ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(NormalSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (PreconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval))) ∧ (¬(CompactSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.InterlockingInterval)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)))) := ⟨fact1517,
    fact1518, fact1519, fact1520, fact1521, fact1522, fact1523, fact1524, fact1525, fact1526,
    fact1527, fact1528, fact1529, fact1530, fact1531, fact1532, fact1533, fact1534, fact1535,
    fact1536, fact1537, fact1538, fact1539, fact1540, fact1541, fact1542, fact1543, fact1544,
    fact1545, fact1546⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises674 : Core.studyRow ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.InterlockingInterval)) = (fun i ↦ (134487040 : Nat).testBit i.val) :=
  Core.mk_realises 134487040 (dec_false fact1517) (dec_false fact1518) (dec_false fact1519)
    (dec_false fact1520) (dec_false fact1521) (dec_false fact1522) (dec_false fact1523) (dec_false
    fact1524) (dec_false fact1525) (dec_false fact1526) (dec_true fact1527) (dec_true fact1528)
    (dec_true fact1529) (dec_false fact1530) (dec_false fact1531) (dec_false fact1532) (dec_false
    fact1533) (dec_false fact1534) (dec_true fact1535) (dec_false fact1536) (dec_false fact1537)
    (dec_false fact1538) (dec_false fact1539) (dec_false fact1540) (dec_false fact1541) (dec_false
    fact1542) (dec_false fact1543) (dec_true fact1544) (dec_false fact1545) (dec_false fact1546)

/-- Existence of the indicated topological profile. -/
theorem existsRow674 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487040 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × (TopologyByExample.InterlockingInterval)), inferInstance,
    realises674⟩
-- 111100000011100000100000000100: wedge(hewitt-condensed-comb, k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness678 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨fact1547, fact1548, fact1549,
    fact1550, fact1551, fact1552, fact1553, fact1554, fact1555, fact1556, fact1557, fact1558,
    fact1559, fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566, fact1567,
    fact1568, fact1569, fact1570, fact1571, fact1572, fact1573, fact1574, fact1575, fact1576⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises678 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.KModifiedHewittCorkscrew.Space)) =
    (fun i ↦ (134487055 : Nat).testBit i.val) :=
  Core.mk_realises 134487055 (dec_true fact1547) (dec_true fact1548) (dec_true fact1549) (dec_true
    fact1550) (dec_false fact1551) (dec_false fact1552) (dec_false fact1553) (dec_false fact1554)
    (dec_false fact1555) (dec_false fact1556) (dec_true fact1557) (dec_true fact1558) (dec_true
    fact1559) (dec_false fact1560) (dec_false fact1561) (dec_false fact1562) (dec_false fact1563)
    (dec_false fact1564) (dec_true fact1565) (dec_false fact1566) (dec_false fact1567) (dec_false
    fact1568) (dec_false fact1569) (dec_false fact1570) (dec_false fact1571) (dec_false fact1572)
    (dec_false fact1573) (dec_true fact1574) (dec_false fact1575) (dec_false fact1576)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07
