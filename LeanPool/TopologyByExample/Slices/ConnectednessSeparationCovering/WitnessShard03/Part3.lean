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
public import LeanPool.TopologyByExample.Spaces.BernsteinNiemytzkiCorkscrew
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.ConeLexicographicSquare
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeIrregularLatticeRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeNonUrysohn
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeNonUrysohnRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeRudin
public import LeanPool.TopologyByExample.Spaces.CorkscrewDispersionTreeUnit
public import LeanPool.TopologyByExample.Spaces.DeletedCorkscrewBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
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
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RealsContinuumPower
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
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
import LeanPool.TopologyByExample.Theorems.SquareConeArcs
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard03.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact649
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

private theorem fact2280 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : PreconnectedSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact182 fact2280
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

private theorem fact2282 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact181 fact2282
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : TopologyByExample.ArcConnectedSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact78 Shared01.fact628
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : LocallyConnectedSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact207 Shared01.fact644
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : LocallyPathConnectedSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact206 Shared01.fact645
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : TopologyByExample.LocallyArcConnectedSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared00.fact954 Shared01.fact641
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic8 _ _ _ fact2283 fact2288 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic8 _ _ _ fact2285 fact2288 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact662
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact661
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact663
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact665
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact654
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(DiscreteTopology (sp31)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact637
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact646
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact631
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact188 Shared01.fact636
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : ¬(CompactSpace (sp31)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : ParacompactSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact221 Shared01.fact648
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(T0Space (sp68)) :=
  have _h4763 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4764 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic97 _ _ _ Shared03.fact836 («conditional_rule.product-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(T1Space (sp68)) :=
  have _h4767 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4768 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic97 _ _ _ Shared01.fact229 («conditional_rule.product-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(T2Space (sp68)) :=
  have _h4771 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4772 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic97 _ _ _ Shared01.fact230 («conditional_rule.product-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(T25Space (sp68)) :=
  have _h4775 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4776 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic97 _ _ _ Shared01.fact235 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  have _h4779 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4780 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic97 _ _ _ Shared01.fact196 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : RegularSpace (sp68) :=
  propLogic5 _ _ _ Shared00.fact266 Shared03.fact821 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : CompletelyRegularSpace (sp68) :=
  propLogic5 _ _ _ Shared00.fact243 Shared01.fact180 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.ContinuumCube))
    (Y := (ℝ × WithTopology Bool ⊤)))

private theorem fact2309 : LindelofSpace ℝ :=
  propLogic3 _ _ Shared03.fact824 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X
    := (ℝ)))

private theorem fact2310 : LindelofSpace (ℝ × WithTopology Bool ⊤) :=
  propLogic77 _ _ _ _ _ fact2309 Shared03.fact689
    («conditional_rule.product-lindelof-compact-factor» (X := (ℝ)) (Y := (WithTopology Bool ⊤)))

private theorem fact2311 : LindelofSpace (sp68) :=
  propLogic99 _ _ _ _ _ Shared01.fact651 fact2310
    («conditional_rule.product-lindelof-compact-factor» (X := (TopologyByExample.ContinuumCube)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : NormalSpace (sp68) :=
  propLogic42 _ _ _ fact2307 fact2311 (fun _ _ ↦ «conditional_rule.regular-lindelof-implies-normal»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(CompletelyNormalSpace (sp68)) :=
  have _h4795 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic28 _ _ Shared02.fact387 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(PerfectlyNormalSpace (sp68)) :=
  have _h4798 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic28 _ _ Shared00.fact238 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : PreconnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared00.fact245 Shared01.fact184 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : TopologyByExample.PathPreconnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared00.fact244 Shared01.fact223 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.ContinuumCube)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : TopologyByExample.ArcConnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared02.fact385 Shared03.fact812 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ ×
    WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : LocallyConnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared02.fact392 Shared01.fact209 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.ContinuumCube))
    (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : LocallyPathConnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared02.fact391 Shared01.fact210 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : TopologyByExample.LocallyArcConnectedSpace (sp68) :=
  propLogic5 _ _ _ Shared02.fact390 Shared01.fact205 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ × WithTopology Bool ⊤)))

private theorem fact2321 : ¬(IndiscreteTopology TopologyByExample.ContinuumCube) :=
  propLogic0 _ _ Shared01.fact652 (fun _ ↦
    «conditional_rule.indiscrete-implies-sequentially-compact» (X :=
    (TopologyByExample.ContinuumCube)))

private theorem fact2322 : ¬(Subsingleton TopologyByExample.ContinuumCube) :=
  propLogic1 _ _ fact2321 (fun _ ↦ «conditional_rule.subsingleton-implies-indiscrete» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic167 _ _ _ fact2322 Shared01.fact227
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact2323 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h4821 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4822 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact262 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  have _h4825 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4826 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TotallyDisconnectedSpace (sp68)) :=
  have _h4829 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4830 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(TotallySeparatedSpace (sp68)) :=
  have _h4833 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4834 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(ZeroDimensionalSpace (sp68)) :=
  have _h4837 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4838 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  have _h4841 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4842 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(DiscreteTopology (sp68)) :=
  have _h4845 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic28 _ _ Shared00.fact251 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  have _h4848 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4849 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  have _h4852 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4853 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic99 _ _ _ _ _ Shared01.fact651 Shared01.fact190
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(CompactSpace (sp68)) :=
  have _h4858 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4859 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic97 _ _ _ Shared01.fact172 («conditional_rule.product-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ParacompactSpace (sp68) :=
  propLogic101 _ _ _ Shared01.fact651 Shared01.fact222
    («conditional_rule.product-compact-paracompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : T0Space (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared01.fact657 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : T1Space (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact382 Shared01.fact67
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : T2Space (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact381 Shared01.fact44
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : T25Space (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact270 Shared00.fact965
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : TopologyByExample.FunctionallyHausdorffSpace (sp56) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact254 Shared00.fact945
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : RegularSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact266 Shared03.fact820
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : CompletelyRegularSpace (sp56) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact243 Shared03.fact819
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : NormalSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact260 Shared01.fact216
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact387
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact238
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : PreconnectedSpace (sp56) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact245 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact244 Shared01.fact181
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : TopologyByExample.ArcConnectedSpace (sp56) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact385 Shared01.fact78
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : LocallyConnectedSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact392 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : LocallyPathConnectedSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact391 Shared01.fact206
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : TopologyByExample.LocallyArcConnectedSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared02.fact390 Shared00.fact954
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

private theorem condition2353 : Nontrivial TopologyByExample.ContinuumCube := by
  have h4896 : Nontrivial TopologyByExample.ContinuumCube := inferInstance
  exact h4896

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  have _h4897 : Nontrivial TopologyByExample.ContinuumCube := condition2353
  propLogic69 _ _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact245 Shared01.fact182
    Shared00.fact948 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact2354 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact262
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact268
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact267
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact269
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact271
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared01.fact653
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(DiscreteTopology (sp56)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact239
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact240
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact248 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(CompactSpace (sp56)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ParacompactSpace (sp56) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact68 Shared00.fact264 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : T0Space (sp59) :=
  propLogic49 _ _ _ Shared02.fact239 Shared00.fact302 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.CompleteErdos)) (Y := (OnePoint
    (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : T1Space (sp59) :=
  propLogic49 _ _ _ Shared02.fact219 Shared00.fact301 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.CompleteErdos)) (Y := (OnePoint
    (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : T2Space (sp59) :=
  propLogic49 _ _ _ Shared02.fact217 Shared00.fact300 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.CompleteErdos)) (Y := (OnePoint
    (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : T25Space (sp59) :=
  propLogic49 _ _ _ Shared02.fact241 Shared00.fact316 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : TopologyByExample.FunctionallyHausdorffSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact228 Shared00.fact303 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : RegularSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact234 Shared00.fact311 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : CompletelyRegularSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact221 Shared00.fact294 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.CompleteErdos))
    (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ParacompactSpace (sp59) :=
  propLogic126 _ _ _ Shared02.fact215 Shared00.fact289
    («conditional_rule.product-paracompact-compact» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : NormalSpace (sp59) :=
  propLogic5 _ _ _ fact2375 fact2370 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp59)))

private theorem fact2377 : FirstCountableTopology TopologyByExample.CompleteErdos :=
  propLogic3 _ _ Shared02.fact212 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X
    := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared00.fact310 Shared02.fact219 fact2377 Shared02.fact224
    («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(PerfectlyNormalSpace (sp59)) :=
  have _h4948 : Nonempty TopologyByExample.CompleteErdos := condition1097
  propLogic28 _ _ Shared00.fact310 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

private theorem condition2380 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := by
  have h4952 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := (by
    let X := WithDiscreteTopology ℝ
    exact (inferInstance))
  exact h4952

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(PreconnectedSpace (sp59)) :=
  have _h4951 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4953 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact225 («conditional_rule.product-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h4956 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4957 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact233 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact2382 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(LocallyConnectedSpace (sp59)) :=
  have _h4962 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4963 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact230 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(LocallyPathConnectedSpace (sp59)) :=
  have _h4966 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4967 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact231 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact2385 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic194 _ _ _ Shared02.fact237 Shared00.fact312
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact2387 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h4976 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4977 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact238 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : TopologyByExample.TotallyPathDisconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact240 Shared00.fact314 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : TotallyDisconnectedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact222 Shared00.fact313 (fun _ _ ↦
    «conditional_rule.product-totally-disconnected.forward» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TotallySeparatedSpace (sp59) :=
  propLogic49 _ _ _ Shared02.fact216 Shared00.fact315 (fun _ _ ↦
    «conditional_rule.product-totally-separated.forward» (X := (TopologyByExample.CompleteErdos))
    (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h4986 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4987 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact223 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h4990 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4991 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact235 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(DiscreteTopology (sp59)) :=
  have _h4994 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic28 _ _ Shared02.fact224 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h4997 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h4998 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic93 _ _ _ Shared00.fact290 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h5001 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5002 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic93 _ _ _ Shared00.fact291 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic215 _ _ _ _ _ Shared02.fact227 Shared00.fact289
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(CompactSpace (sp59)) :=
  have _h5007 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5008 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic68 _ _ _ Shared02.fact210 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : T0Space (sp60) :=
  propLogic137 _ _ _ Shared02.fact239 Shared00.fact302 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : T1Space (sp60) :=
  propLogic137 _ _ _ Shared02.fact219 Shared00.fact301 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : T2Space (sp60) :=
  propLogic137 _ _ _ Shared02.fact217 Shared00.fact300 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : T25Space (sp60) :=
  propLogic137 _ _ _ Shared02.fact241 Shared00.fact316 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : TopologyByExample.FunctionallyHausdorffSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact228 Shared00.fact303
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : RegularSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact234 Shared00.fact311 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : CompletelyRegularSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact221 Shared00.fact294 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : NormalSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact218 Shared00.fact308 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : CompletelyNormalSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact214 Shared00.fact292 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic93 _ _ _ Shared00.fact310 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(PreconnectedSpace (sp60)) :=
  have _h5031 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5032 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h5035 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5036 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact2411 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic0 _ _ fact2410 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact2416 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h5051 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5052 : Nonempty (OnePoint (WithDiscreteTopology ℝ)) := condition2380
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : TopologyByExample.TotallyPathDisconnectedSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact240 Shared00.fact314
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : TotallyDisconnectedSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact222 Shared00.fact313 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : TotallySeparatedSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact216 Shared00.fact315 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(DiscreteTopology (sp60)) :=
  propLogic68 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic93 _ _ _ Shared00.fact290 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic93 _ _ _ Shared00.fact291 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact227 Shared00.fact297
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(CompactSpace (sp60)) :=
  propLogic68 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ParacompactSpace (sp60) :=
  propLogic137 _ _ _ Shared02.fact215 Shared00.fact309 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (OnePoint (WithDiscreteTopology ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : T0Space (sp67) :=
  propLogic138 _ _ _ Shared02.fact37 Shared02.fact239 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : T1Space (sp67) :=
  propLogic138 _ _ _ Shared02.fact2 Shared02.fact219 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : T2Space (sp67) :=
  propLogic138 _ _ _ Shared02.fact1 Shared02.fact217 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : T25Space (sp67) :=
  propLogic138 _ _ _ Shared02.fact39 Shared02.fact241 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : TopologyByExample.FunctionallyHausdorffSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact28 Shared02.fact228
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : RegularSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact35 Shared02.fact234 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : CompletelyRegularSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact21 Shared02.fact221 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : NormalSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact16 Shared02.fact218 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : CompletelyNormalSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact15 Shared02.fact214 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : PerfectlyNormalSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact25 Shared02.fact213 («conditional_rule.sum-perfectly-normal» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : TotallyDisconnectedSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact19 Shared02.fact222 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(DiscreteTopology (sp67)) :=
  propLogic100 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(PreconnectedSpace (sp67)) :=
  propLogic38 _ _ _ fact2440 fact2441 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologyByExample.PathPreconnectedSpace (sp67)) :=
  propLogic1 _ _ fact2442 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic0 _ _ fact2443 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(LocallyConnectedSpace (sp67)) :=
  propLogic100 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(LocallyPathConnectedSpace (sp67)) :=
  propLogic100 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic100 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(TopologyByExample.BiconnectedSpace (sp67)) :=
  propLogic0 _ _ fact2442 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.HasDispersionPoint (sp67)) :=
  propLogic1 _ _ fact2448 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(TopologyByExample.StronglyConnectedSpace (sp67)) :=
  propLogic169 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : TopologyByExample.TotallyPathDisconnectedSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact38 Shared02.fact240
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : TotallySeparatedSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact0 Shared02.fact216 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(TopologyByExample.ScatteredSpace (sp67)) :=
  propLogic97 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic100 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic100 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : TopologyByExample.CountablyMetacompactSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact24 Shared02.fact227 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(CompactSpace (sp67)) :=
  propLogic100 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ParacompactSpace (sp67) :=
  propLogic138 _ _ _ Shared02.fact34 Shared02.fact215 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(T0Space (sp78)) :=
  propLogic93 _ _ _ Shared02.fact1151 («conditional_rule.sum-t0» (X := (ℕ)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(T1Space (sp78)) :=
  propLogic93 _ _ _ Shared02.fact1153 («conditional_rule.sum-t1» (X := (ℕ)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(T2Space (sp78)) :=
  propLogic93 _ _ _ Shared02.fact1155 («conditional_rule.sum-t2» (X := (ℕ)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(T25Space (sp78)) :=
  propLogic93 _ _ _ Shared02.fact1157 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  propLogic93 _ _ _ Shared02.fact1140 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : RegularSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact703 Shared02.fact1149 («conditional_rule.sum-regular» (X := (ℕ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : CompletelyRegularSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact679 Shared02.fact1136 («conditional_rule.sum-completely-regular»
    (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : NormalSpace (sp78) :=
  propLogic137 _ _ _ Shared02.fact268 Shared02.fact1147 («conditional_rule.sum-normal» (X := (ℕ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : CompletelyNormalSpace (sp78) :=
  propLogic137 _ _ _ Shared02.fact250 Shared02.fact1133 («conditional_rule.sum-completely-normal»
    (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : PerfectlyNormalSpace (sp78) :=
  propLogic137 _ _ _ fact1961 Shared02.fact1132 («conditional_rule.sum-perfectly-normal» (X := (ℕ))
    (Y := (WithTopology (ℝ) ⊤)))

private theorem condition2470 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h5159 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h5159
  have h5158 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h5159
    exact (inferInstance))
  exact h5158

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(PreconnectedSpace (sp78)) :=
  have _h5157 : Nonempty ℕ := condition1152
  have _h5160 : Nonempty (WithTopology (ℝ) ⊤) := condition2470
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TopologyByExample.PathPreconnectedSpace (sp78)) :=
  have _h5163 : Nonempty ℕ := condition1152
  have _h5164 : Nonempty (WithTopology (ℝ) ⊤) := condition2470
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  propLogic0 _ _ fact2472 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : LocallyConnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared02.fact265 Shared02.fact1143 («conditional_rule.sum-locally-connected»
    (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : LocallyPathConnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared02.fact266 Shared02.fact874
    («conditional_rule.sum-locally-path-connected» (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : TopologyByExample.LocallyArcConnectedSpace (sp78) :=
  propLogic137 _ _ _ Shared02.fact264 Shared02.fact873
    («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  propLogic0 _ _ fact2471 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic8 _ _ _ fact2474 fact2472 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(TopologyByExample.StronglyConnectedSpace (sp78)) :=
  have _h5179 : Nonempty ℕ := condition1152
  have _h5180 : Nonempty (WithTopology (ℝ) ⊤) := condition2470
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ)) (Y := (WithTopology (ℝ)
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp78)) :=
  propLogic93 _ _ _ Shared02.fact878 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ))
    (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(TotallyDisconnectedSpace (sp78)) :=
  propLogic93 _ _ _ Shared00.fact458 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TotallySeparatedSpace (sp78)) :=
  propLogic93 _ _ _ Shared00.fact460 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ZeroDimensionalSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact678 Shared02.fact1135 («conditional_rule.sum-zero-dimensional» (X
    := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  propLogic93 _ _ _ Shared00.fact455 («conditional_rule.sum-scattered» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(DiscreteTopology (sp78)) :=
  propLogic93 _ _ _ Shared02.fact877 («conditional_rule.sum-discrete» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic93 _ _ _ Shared00.fact433 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic93 _ _ _ Shared00.fact434 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact688 Shared00.fact442
    («conditional_rule.sum-countably-metacompact» (X := (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(CompactSpace (sp78)) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y := (WithTopology
    (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ParacompactSpace (sp78) :=
  propLogic137 _ _ _ Shared03.fact699 Shared00.fact451 («conditional_rule.sum-paracompact» (X :=
    (ℕ)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : T0Space (sp77) :=
  propLogic137 _ _ _ Shared02.fact261 Shared03.fact1029 («conditional_rule.sum-t0» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(T1Space (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(T2Space (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(T25Space (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(RegularSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(CompletelyRegularSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : NormalSpace (sp77) :=
  propLogic137 _ _ _ Shared02.fact268 Shared03.fact1037 («conditional_rule.sum-normal» (X := (ℕ))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(CompletelyNormalSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(PreconnectedSpace (sp77)) :=
  have _h5225 : Nonempty ℕ := condition1152
  have _h5226 : Nonempty TopologyByExample.PosetTwoZeros := condition2049
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h5229 : Nonempty ℕ := condition1152
  have _h5230 : Nonempty TopologyByExample.PosetTwoZeros := condition2049
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact2502 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : LocallyConnectedSpace (sp77) :=
  propLogic137 _ _ _ Shared02.fact265 Shared03.fact1035 («conditional_rule.sum-locally-connected»
    (X := (ℕ)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : LocallyPathConnectedSpace (sp77) :=
  propLogic137 _ _ _ Shared02.fact266 Shared03.fact1036
    («conditional_rule.sum-locally-path-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1034 («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact2501 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic8 _ _ _ fact2504 fact2502 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h5245 : Nonempty ℕ := condition1152
  have _h5246 : Nonempty TopologyByExample.PosetTwoZeros := condition2049
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TotallyDisconnectedSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(TotallySeparatedSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(ZeroDimensionalSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : TopologyByExample.ScatteredSpace (sp77) :=
  propLogic137 _ _ _ Shared02.fact243 Shared03.fact1006 («conditional_rule.sum-scattered» (X :=
    (ℕ)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(DiscreteTopology (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1027 («conditional_rule.sum-discrete» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1014 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic93 _ _ _ Shared03.fact1015 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y
    := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact688 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(CompactSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ParacompactSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact699 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (ℕ)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact2521 : T0Space (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact261 («conditional_rule.open-extension-t0» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : T0Space (sp73) :=
  propLogic137 _ _ _ Shared02.fact261 fact2521 («conditional_rule.sum-t0» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2523 : ¬(T1Space (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5276 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(T1Space (sp73)) :=
  propLogic93 _ _ _ fact2523 («conditional_rule.sum-t1» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2525 : ¬(T2Space (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5281 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : ¬(T2Space (sp73)) :=
  propLogic93 _ _ _ fact2525 («conditional_rule.sum-t2» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2527 : ¬(T25Space (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5286 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(T25Space (sp73)) :=
  propLogic93 _ _ _ fact2527 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2529 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5291 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic93 _ _ _ fact2529 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2531 : ¬(RegularSpace (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5296 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(RegularSpace (sp73)) :=
  propLogic93 _ _ _ fact2531 («conditional_rule.sum-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2533 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5301 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic93 _ _ _ fact2533 («conditional_rule.sum-completely-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2535 : NormalSpace (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : NormalSpace (sp73) :=
  propLogic137 _ _ _ Shared02.fact268 fact2535 («conditional_rule.sum-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2537 : CompletelyNormalSpace (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact250 («conditional_rule.open-extension-completely-normal» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : CompletelyNormalSpace (sp73) :=
  propLogic137 _ _ _ Shared02.fact250 fact2537 («conditional_rule.sum-completely-normal» (X := (ℕ))
    (Y := (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2539 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5314 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic93 _ _ _ fact2539 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2541 : Countable (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact254 («conditional_rule.open-extension-countable» (X := (ℕ)))

private theorem fact2542 : Countable (sp73) :=
  propLogic137 _ _ _ Shared02.fact254 fact2541 («conditional_rule.sum-countable» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  propLogic176 _ _ _ Shared03.fact707 («conditional_rule.sum-strongly-connected-summands» (X :=
    (ℕ)) (Y := (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(PreconnectedSpace (sp73)) :=
  propLogic8 _ _ _ fact2542 fact2543 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (sp73)))

private theorem fact2545 : TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact243 («conditional_rule.open-extension-scattered» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : TopologyByExample.ScatteredSpace (sp73) :=
  propLogic137 _ _ _ Shared02.fact243 fact2545 («conditional_rule.sum-scattered» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  propLogic8 _ _ _ fact2546 fact2543 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact2547 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

private theorem fact2549 : LocallyConnectedSpace (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact265 («conditional_rule.open-extension-locally-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : LocallyConnectedSpace (sp73) :=
  propLogic137 _ _ _ Shared02.fact265 fact2549 («conditional_rule.sum-locally-connected» (X := (ℕ))
    (Y := (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2551 : LocallyPathConnectedSpace (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact266 («conditional_rule.open-extension-locally-path-connected» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : LocallyPathConnectedSpace (sp73) :=
  propLogic137 _ _ _ Shared02.fact266 fact2551 («conditional_rule.sum-locally-path-connected» (X :=
    (ℕ)) (Y := (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2553 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (ℕ))) :=
  have _h5344 : Nonempty ℕ := condition1152
  propLogic24 _ _ Shared02.fact277
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X := (ℕ)))

private theorem fact2554 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (ℕ))) :=
  propLogic216 _ _ _ fact2553 («conditional_rule.open-extension-locally-arc-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic93 _ _ _ fact2554 («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic8 _ _ _ fact2550 fact2543 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic8 _ _ _ fact2550 fact2543 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp73)))

private theorem fact2558 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5354 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic93 _ _ _ fact2558 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2560 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5359 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic93 _ _ _ fact2560 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2562 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5364 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic93 _ _ _ fact2562 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2564 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5369 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic93 _ _ _ fact2564 («conditional_rule.sum-zero-dimensional» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2566 : ¬(DiscreteTopology (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5374 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(DiscreteTopology (sp73)) :=
  propLogic93 _ _ _ fact2566 («conditional_rule.sum-discrete» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2568 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (ℕ))) :=
  have _h5379 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic93 _ _ _ fact2568 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2570 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (ℕ))) :=
  have _h5384 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic93 _ _ _ fact2570 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2572 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (ℕ)))

private theorem fact2573 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic3 _ _ fact2572 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic137 _ _ _ Shared03.fact688 fact2573 («conditional_rule.sum-countably-metacompact» (X :=
    (ℕ)) (Y := (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(CompactSpace (sp73)) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

private theorem fact2576 : ParacompactSpace (TopologyByExample.OpenExtension (ℕ)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ParacompactSpace (sp73) :=
  propLogic137 _ _ _ Shared03.fact699 fact2576 («conditional_rule.sum-paracompact» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : T0Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact239 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : T1Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact219 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : T2Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact217 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : T25Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact241 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : TopologyByExample.FunctionallyHausdorffSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact228 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : RegularSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact234 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : CompletelyRegularSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact221 Shared03.fact782 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : NormalSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact218 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : CompletelyNormalSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact214 Shared03.fact1052 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : PerfectlyNormalSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact213 Shared03.fact1051 («conditional_rule.sum-perfectly-normal» (X
    := (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

private theorem condition2588 : Nonempty ℚ := by
  have h5421 : Nonempty ℚ := inferInstance
  exact h5421

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : ¬(PreconnectedSpace (sp75)) :=
  have _h5420 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5422 : Nonempty ℚ := condition2588
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(TopologyByExample.PathPreconnectedSpace (sp75)) :=
  have _h5425 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5426 : Nonempty ℚ := condition2588
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact2590 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(LocallyConnectedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(LocallyPathConnectedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic0 _ _ fact2589 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic1 _ _ fact2595 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  have _h5441 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h5442 : Nonempty ℚ := condition2588
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : TopologyByExample.TotallyPathDisconnectedSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact240 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : TotallyDisconnectedSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact222 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : TotallySeparatedSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact216 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(ZeroDimensionalSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(DiscreteTopology (sp75)) :=
  propLogic100 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : TopologicalSpace.MetrizableSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact212 Shared03.fact758 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic97 _ _ _ Shared03.fact1050 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact227 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(CompactSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ParacompactSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact215 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : T0Space (OnePoint (ℕ)) :=
  propLogic26 _ _ Shared02.fact261 («conditional_rule.one-point-compactification-t0» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : T0Space ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact261 fact2609 («conditional_rule.sum-t0» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : T1Space (OnePoint (ℕ)) :=
  propLogic26 _ _ Shared02.fact274 («conditional_rule.one-point-compactification-t1» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : T1Space ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact274 fact2611 («conditional_rule.sum-t1» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

private theorem fact2613 : WeaklyLocallyCompactSpace ℕ :=
  propLogic4 _ _ Shared03.fact669 (fun _ ↦
    «conditional_rule.discrete-implies-weakly-locally-compact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : T2Space (OnePoint (ℕ)) :=
  propLogic34 _ _ _ Shared02.fact273 fact2613 («conditional_rule.one-point-compactification-t2» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : T2Space ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact273 fact2614 («conditional_rule.sum-t2» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : T25Space (OnePoint (ℕ)) :=
  propLogic37 _ _ _ Shared02.fact273 fact2613
    («conditional_rule.one-point-compactification-urysohn» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : T25Space ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact279 fact2616 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : CompletelyRegularSpace (OnePoint (ℕ)) :=
  propLogic30 _ _ _ _ Shared02.fact273 fact2613
    («conditional_rule.one-point-compactification-completely-regular-iff» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : TopologyByExample.FunctionallyHausdorffSpace (OnePoint (ℕ)) :=
  propLogic6 _ _ _ fact2618 fact2609 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : TopologyByExample.FunctionallyHausdorffSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact262 fact2619 («conditional_rule.sum-functionally-hausdorff» (X :=
    (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : RegularSpace (OnePoint (ℕ)) :=
  propLogic30 _ _ _ _ Shared02.fact273 fact2613
    («conditional_rule.one-point-compactification-regular-iff» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : RegularSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared03.fact703 fact2621 («conditional_rule.sum-regular» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : CompletelyRegularSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared03.fact679 fact2618 («conditional_rule.sum-completely-regular» (X :=
    (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : NormalSpace (OnePoint (ℕ)) :=
  propLogic30 _ _ _ _ Shared02.fact273 fact2613
    («conditional_rule.one-point-compactification-normal» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : NormalSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact268 fact2624 («conditional_rule.sum-normal» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : CompletelyNormalSpace (OnePoint (ℕ)) :=
  propLogic29 _ _ _ _ Shared02.fact250 Shared02.fact273 fact2613
    («conditional_rule.one-point-compactification-completely-normal-of-t2» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : CompletelyNormalSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact250 fact2626 («conditional_rule.sum-completely-normal» (X := (ℕ))
    (Y := (OnePoint (ℕ))))

private theorem fact2628 : Countable (OnePoint (ℕ)) :=
  propLogic26 _ _ Shared02.fact254 («conditional_rule.one-point-compactification-countable» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : PerfectlyNormalSpace (OnePoint (ℕ)) :=
  propLogic117 _ _ _ _ fact2628 fact2611 fact2624 (fun _ _ _ ↦
    «conditional_rule.countable-t1-normal-implies-perfectly-normal» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : PerfectlyNormalSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ fact1961 fact2629 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : TopologyByExample.ScatteredSpace (OnePoint (ℕ)) :=
  propLogic26 _ _ Shared02.fact243 («conditional_rule.one-point-compactification-scattered» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : TotallyDisconnectedSpace (OnePoint (ℕ)) :=
  propLogic41 _ _ _ fact2631 fact2611 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : TotallyDisconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact276 fact2632 («conditional_rule.sum-totally-disconnected» (X :=
    (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(DiscreteTopology (OnePoint (ℕ))) :=
  propLogic32 _ _ Shared03.fact671 («conditional_rule.one-point-compactification-not-discrete» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(DiscreteTopology ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic93 _ _ _ fact2634 («conditional_rule.sum-discrete» (X := (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(PreconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic38 _ _ _ fact2633 fact2635 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := ((ℕ) ⊕ (OnePoint
    (ℕ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : TopologyByExample.ScatteredSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact243 fact2631 («conditional_rule.sum-scattered» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic176 _ _ _ Shared03.fact707 («conditional_rule.sum-strongly-connected-summands» (X :=
    (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : ¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic8 _ _ _ fact2637 fact2638 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := ((ℕ) ⊕ (OnePoint
    (ℕ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic0 _ _ fact2639 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((ℕ) ⊕ (OnePoint (ℕ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(LocallyConnectedSpace (OnePoint (ℕ))) :=
  propLogic39 _ _ _ fact2632 fact2634 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X := (OnePoint
    (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(LocallyConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic93 _ _ _ fact2641 («conditional_rule.sum-locally-connected» (X := (ℕ)) (Y := (OnePoint
    (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint (ℕ))) :=
  propLogic39 _ _ _ fact2631 fact2634 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(LocallyPathConnectedSpace (OnePoint (ℕ))) :=
  propLogic7 _ _ _ fact2614 fact2643 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(LocallyPathConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic93 _ _ _ fact2644 («conditional_rule.sum-locally-path-connected» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic93 _ _ _ fact2643 («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic8 _ _ _ fact2637 fact2638 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := ((ℕ) ⊕ (OnePoint
    (ℕ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : CompactSpace (OnePoint (ℕ)) :=
  propLogic25 _ («conditional_rule.one-point-compactification-compact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ParacompactSpace (OnePoint (ℕ)) :=
  propLogic4 _ _ fact2648 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (OnePoint
    (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ParacompactSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared03.fact699 fact2649 («conditional_rule.sum-paracompact» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(CompactSpace ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.sum-compact» (X := (ℕ)) (Y := (OnePoint
    (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕ (OnePoint (ℕ)))) :=
  propLogic174 _ _ _ _ fact2650 fact2637 fact2651 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := ((ℕ) ⊕
    (OnePoint (ℕ)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : TopologyByExample.TotallyPathDisconnectedSpace (OnePoint (ℕ)) :=
  propLogic41 _ _ _ fact2628 fact2611 (fun _ _ ↦
    «conditional_rule.countable-t1-implies-totally-path-disconnected» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : TopologyByExample.TotallyPathDisconnectedSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact277 fact2653 («conditional_rule.sum-totally-path-disconnected» (X
    := (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ZeroDimensionalSpace (OnePoint (ℕ)) :=
  propLogic126 _ _ _ Shared03.fact678 fact2613
    («conditional_rule.one-point-compactification-zero-dimensional-weakly-locally-compact» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : TotallySeparatedSpace (OnePoint (ℕ)) :=
  propLogic42 _ _ _ fact2655 fact2609 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : TotallySeparatedSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact275 fact2656 («conditional_rule.sum-totally-separated» (X := (ℕ))
    (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ZeroDimensionalSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared03.fact678 fact2655 («conditional_rule.sum-zero-dimensional» (X := (ℕ))
    (Y := (OnePoint (ℕ))))

private theorem fact2659 : TopologyByExample.EmbeddableInRealLine (OnePoint (ℕ)) :=
  propLogic217 _ _ _ _ _ _ _ _ Shared03.fact669 Shared02.fact254
    («conditional_rule.one-point-compactification-polish-clauses» (X := (ℕ)))

private theorem fact2660 : SecondCountableTopology (OnePoint (ℕ)) :=
  propLogic4 _ _ fact2659 (fun _ ↦
    «conditional_rule.embeddable-in-real-line-implies-second-countable» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : TopologicalSpace.MetrizableSpace (OnePoint (ℕ)) :=
  propLogic177 _ _ _ _ fact2621 fact2614 fact2660 (fun _ _ _ ↦
    «conditional_rule.regular-t2-second-countable-implies-metrizable» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : TopologicalSpace.MetrizableSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared03.fact698 fact2661 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y :=
    (OnePoint (ℕ))))

private theorem fact2663 : WeaklyLocallyCompactSpace (OnePoint (ℕ)) :=
  propLogic4 _ _ fact2648 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : TopologicalSpace.IsCompletelyMetrizableSpace (OnePoint (ℕ)) :=
  propLogic5 _ _ _ fact2661 fact2663 (fun _ _ ↦
    «conditional_rule.metrizable-weakly-locally-compact-implies-completely-metrizable» (X :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared02.fact248 fact2664 («conditional_rule.sum-completely-metrizable» (X :=
    (ℕ)) (Y := (OnePoint (ℕ))))

private theorem fact2666 : TopologyByExample.MetacompactSpace (OnePoint (ℕ)) :=
  propLogic6 _ _ _ fact2628 fact2611 (fun _ _ ↦ «conditional_rule.countable-t1-implies-metacompact»
    (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : TopologyByExample.CountablyMetacompactSpace (OnePoint (ℕ)) :=
  propLogic3 _ _ fact2666 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕ (OnePoint (ℕ))) :=
  propLogic137 _ _ _ Shared03.fact688 fact2667 («conditional_rule.sum-countably-metacompact» (X :=
    (ℕ)) (Y := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(TopologyByExample.BiconnectedSpace ℕ) :=
  propLogic0 _ _ Shared03.fact684 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.HasDispersionPoint ℕ) :=
  propLogic174 _ _ _ _ Shared03.fact699 Shared02.fact243 Shared03.fact671 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(T0Space (sp23)) :=
  propLogic97 _ _ _ Shared01.fact342 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(T1Space (sp23)) :=
  propLogic97 _ _ _ Shared01.fact343 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(T2Space (sp23)) :=
  propLogic97 _ _ _ Shared01.fact344 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(T25Space (sp23)) :=
  propLogic97 _ _ _ Shared01.fact345 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic97 _ _ _ Shared01.fact346 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : RegularSpace (sp23) :=
  propLogic138 _ _ _ Shared00.fact266 Shared01.fact360 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : CompletelyRegularSpace (sp23) :=
  propLogic138 _ _ _ Shared00.fact243 Shared01.fact329 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : NormalSpace (sp23) :=
  propLogic138 _ _ _ Shared00.fact260 Shared01.fact354 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

private theorem condition2681 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := by
  have h5612 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := inferInstance
  exact h5612

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : ¬(PreconnectedSpace (sp23)) :=
  have _h5611 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5613 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := condition2681
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  have _h5616 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5617 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := condition2681
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic0 _ _ fact2683 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : LocallyConnectedSpace (sp23) :=
  propLogic138 _ _ _ Shared02.fact392 Shared01.fact320 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic97 _ _ _ Shared01.fact322 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic97 _ _ _ Shared01.fact348 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic0 _ _ fact2682 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic8 _ _ _ fact2685 fact2683 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  have _h5632 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5633 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := condition2681
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : ¬(DiscreteTopology (sp23)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic138 _ _ _ Shared00.fact248 Shared01.fact339
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : CompactSpace (sp23) :=
  propLogic138 _ _ _ Shared01.fact651 Shared01.fact318 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : ParacompactSpace (sp23) :=
  propLogic138 _ _ _ Shared00.fact264 Shared01.fact356 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : T0Space (sp50) :=
  propLogic137 _ _ _ Shared01.fact657 Shared03.fact941 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : T1Space (sp50) :=
  propLogic137 _ _ _ Shared02.fact382 Shared00.fact657 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : T2Space (sp50) :=
  propLogic137 _ _ _ Shared02.fact381 Shared01.fact890 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : T25Space (sp50) :=
  propLogic137 _ _ _ Shared00.fact270 Shared00.fact666 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : TopologyByExample.FunctionallyHausdorffSpace (sp50) :=
  propLogic137 _ _ _ Shared00.fact254 Shared00.fact636
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : RegularSpace (sp50) :=
  propLogic137 _ _ _ Shared00.fact266 Shared02.fact506 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : CompletelyRegularSpace (sp50) :=
  propLogic137 _ _ _ Shared00.fact243 Shared02.fact488 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : NormalSpace (sp50) :=
  propLogic137 _ _ _ Shared00.fact260 Shared03.fact468 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(CompletelyNormalSpace (sp50)) :=
  propLogic68 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(PerfectlyNormalSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

private theorem condition2712 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h5679 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h5679

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(PreconnectedSpace (sp50)) :=
  have _h5678 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5680 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition2712
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : ¬(TopologyByExample.PathPreconnectedSpace (sp50)) :=
  have _h5683 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5684 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition2712
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  propLogic0 _ _ fact2714 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : LocallyConnectedSpace (sp50) :=
  propLogic137 _ _ _ Shared02.fact392 Shared03.fact417 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic93 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ¬(TopologyByExample.BiconnectedSpace (sp50)) :=
  propLogic0 _ _ fact2713 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic12 _ _ _ fact2703 fact2720 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : ¬(TopologyByExample.StronglyConnectedSpace (sp50)) :=
  have _h5701 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5702 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition2712
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : ¬(TotallyDisconnectedSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : ¬(TotallySeparatedSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(ZeroDimensionalSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic68 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(DiscreteTopology (sp50)) :=
  propLogic68 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  propLogic68 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic137 _ _ _ Shared00.fact248 Shared03.fact445
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : CompactSpace (sp50) :=
  propLogic137 _ _ _ Shared01.fact651 Shared03.fact442 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ParacompactSpace (sp50) :=
  propLogic137 _ _ _ Shared00.fact264 Shared02.fact504 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : CompactSpace (sp41) :=
  propLogic61 _ _ _ fact397 fact422 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ParacompactSpace (sp41) :=
  propLogic81 _ _ _ fact397 fact1278 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(T0Space (sp24)) :=
  propLogic47 _ _ fact523 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(T1Space (sp24)) :=
  propLogic1 _ _ fact2735 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp24)))

private theorem fact2737 : WeaklyLocallyCompactSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact2738 : WeaklyLocallyCompactSpace (sp24) :=
  propLogic45 _ _ _ fact523 fact2737
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(RegularSpace (sp24)) :=
  propLogic46 _ _ _ fact523 fact539 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(T2Space (sp24)) :=
  propLogic39 _ _ _ fact2738 fact2739 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(T25Space (sp24)) :=
  propLogic1 _ _ fact2740 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic0 _ _ fact2741 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic44 _ _ _ fact523 fact542 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : NormalSpace (sp24) :=
  propLogic45 _ _ _ fact523 fact545 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic13 _ _ fact1257 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic44 _ _ _ fact523 fact2745 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : ¬(PerfectlyNormalSpace (sp51)) :=
  have _h5754 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic46 _ _ _ fact523 fact2747 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : PreconnectedSpace (sp24) :=
  propLogic43 _ _ _ fact523 fact550 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic45 _ _ _ fact523 fact553 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic43 _ _ _ fact523 fact557 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2752 : LocallyConnectedSpace (sp24) :=
  propLogic45 _ _ _ fact523 fact560 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic13 _ _ fact444 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic46 _ _ _ fact523 fact2753
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic47 _ _ fact523 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  propLogic24 _ _ fact523 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact2756 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic47 _ _ fact523 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic47 _ _ fact523 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic0 _ _ fact2759 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic1 _ _ fact2740 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic47 _ _ fact523 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic0 _ _ fact2735 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(DiscreteTopology (sp24)) :=
  propLogic0 _ _ fact2762 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic0 _ _ fact2739 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic8 _ _ _ fact2752 fact2754 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp24)))

private theorem fact2767 : TopologyByExample.CountablyParacompactSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic3 _ _ fact2767 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic43 _ _ _ fact523 fact2768
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : CompactSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : CompactSpace (sp24) :=
  propLogic43 _ _ _ fact523 fact2770 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ParacompactSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : ParacompactSpace (sp24) :=
  propLogic45 _ _ _ fact523 fact2772 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : CompactSpace (sp40) :=
  propLogic61 _ _ _ fact397 fact422 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ParacompactSpace (sp40) :=
  propLogic81 _ _ _ fact397 fact1278 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact2776 : ¬(∀ S : Set (Set TopologyByExample.ConeLexicographicSquare), (∀ s ∈ S,
    IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
    TopologyByExample.ConeLexicographicSquare.not_countableChainCondition

private theorem fact2777 : ¬(PreirreducibleSpace TopologyByExample.ConeLexicographicSquare) :=
  propLogic1 _ _ fact2776 (fun _ ↦
    «conditional_rule.hyperconnected-implies-countable-chain-condition» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic53 _ _ _ _ fact395 fact441 fact2777 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact2779 : ¬(IndiscreteTopology TopologyByExample.ConeLexicographicSquare) :=
  propLogic0 _ _ fact444 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic48 _ _ _ fact479 fact2779 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2781 : ¬(T0Space (sp29)) :=
  propLogic97 _ _ _ Shared02.fact395 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(T1Space (sp29)) :=
  propLogic97 _ _ _ fact2099 («conditional_rule.sum-t1» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : ¬(T2Space (sp29)) :=
  propLogic97 _ _ _ fact2101 («conditional_rule.sum-t2» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(T25Space (sp29)) :=
  propLogic97 _ _ _ fact2103 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic97 _ _ _ fact2105 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : RegularSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact266 fact2107 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : CompletelyRegularSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact243 fact2109 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : NormalSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact260 fact2111 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

private theorem condition2791 : Nonempty (sp57) := by
  have h5841 : Nonempty (sp57) := inferInstance
  exact h5841

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : ¬(PreconnectedSpace (sp29)) :=
  have _h5840 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5842 : Nonempty (sp57) := condition2791
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  have _h5845 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5846 : Nonempty (sp57) := condition2791
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic0 _ _ fact2793 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : LocallyConnectedSpace (sp29) :=
  propLogic138 _ _ _ Shared02.fact392 Shared02.fact393 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : LocallyPathConnectedSpace (sp29) :=
  propLogic138 _ _ _ Shared02.fact391 Shared02.fact394
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic97 _ _ _ Shared02.fact389 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic0 _ _ fact2792 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic8 _ _ _ fact2795 fact2793 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  have _h5861 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5862 : Nonempty (sp57) := condition2791
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2803 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ¬(DiscreteTopology (sp29)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact248 fact2142 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : CompactSpace (sp57) :=
  propLogic61 _ _ _ Shared02.fact384 Shared01.fact651
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : CompactSpace (sp29) :=
  propLogic138 _ _ _ Shared01.fact651 fact2810 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : ParacompactSpace (sp29) :=
  propLogic138 _ _ _ Shared00.fact264 fact2145 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic24 _ _ Shared02.fact384 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2814 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact2813 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : CompactSpace (sp58) :=
  propLogic61 _ _ _ Shared02.fact384 Shared01.fact651
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic24 _ _ Shared02.fact384 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact2816 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : ¬(T0Space (sp71)) :=
  have _h5900 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5901 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2819 : ¬(T0Space (sp35)) :=
  propLogic157 _ _ _ fact2818 («conditional_rule.sum-t0» (X := (TopologyByExample.ContinuumCube))
    (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : ¬(T1Space (sp71)) :=
  have _h5906 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5907 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : ¬(T1Space (sp35)) :=
  propLogic157 _ _ _ fact2820 («conditional_rule.sum-t1» (X := (TopologyByExample.ContinuumCube))
    (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : ¬(T2Space (sp71)) :=
  have _h5912 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5913 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : ¬(T2Space (sp35)) :=
  propLogic157 _ _ _ fact2822 («conditional_rule.sum-t2» (X := (TopologyByExample.ContinuumCube))
    (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : ¬(T25Space (sp71)) :=
  have _h5918 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5919 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : ¬(T25Space (sp35)) :=
  propLogic157 _ _ _ fact2824 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  have _h5924 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5925 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic157 _ _ _ fact2826 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : RegularSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact266 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : RegularSpace (sp35) :=
  propLogic158 _ _ _ Shared00.fact266 fact2828 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : CompletelyRegularSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact243 Shared03.fact681 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (TopologyByExample.ContinuumCube))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : CompletelyRegularSpace (sp35) :=
  propLogic158 _ _ _ Shared00.fact243 fact2830 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : NormalSpace (sp71) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ Shared00.fact260 Shared00.fact247 Shared03.fact689
    Shared03.fact704 Shared03.fact825
    («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2833 : NormalSpace (sp35) :=
  propLogic158 _ _ _ Shared00.fact260 fact2832 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic159 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2835 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

private theorem condition2836 : Nonempty (sp71) := by
  have h5947 : Nonempty TopologyByExample.ContinuumCube := condition1493
  let : Nonempty TopologyByExample.ContinuumCube := h5947
  have h5948 : Nonempty (WithTopology Bool ⊤) := condition722
  let : Nonempty (WithTopology Bool ⊤) := h5948
  have h5946 : Nonempty (sp71) := inferInstance
  exact h5946

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : ¬(PreconnectedSpace (sp35)) :=
  have _h5945 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5949 : Nonempty (sp71) := condition2836
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  have _h5952 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5953 : Nonempty (sp71) := condition2836
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact2838 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : LocallyConnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared02.fact392 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.ContinuumCube))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2841 : LocallyConnectedSpace (sp35) :=
  propLogic158 _ _ _ Shared02.fact392 fact2840 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2842 : LocallyPathConnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared02.fact391 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : LocallyPathConnectedSpace (sp35) :=
  propLogic158 _ _ _ Shared02.fact391 fact2842 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : TopologyByExample.LocallyArcConnectedSpace (sp71) :=
  have _h5967 : Nontrivial TopologyByExample.ContinuumCube := condition2353
  propLogic131 _ _ _ _ Shared02.fact385 Shared02.fact390 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : TopologyByExample.LocallyArcConnectedSpace (sp35) :=
  propLogic158 _ _ _ Shared02.fact390 fact2844 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2846 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic0 _ _ fact2837 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp35)))

private theorem fact2847 : BaireSpace TopologyByExample.ContinuumCube :=
  propLogic5 _ _ _ Shared00.fact246 Shared00.fact266 (fun _ _ ↦
    «conditional_rule.countably-compact-regular-implies-baire» (X :=
    (TopologyByExample.ContinuumCube)))

private theorem fact2848 : ¬(TopologyByExample.HasIsolatedPoint TopologyByExample.ContinuumCube) :=
  propLogic54 _ _ _ _ Shared00.fact245 Shared02.fact382 fact2322 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.ContinuumCube)))

private theorem fact2849 : ¬(TopologyByExample.HasCountableDispersionSet (sp71)) :=
  have _h5979 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5980 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic218 _ _ _ _ _ _ _ _ _ _ _ _ _ fact2847 Shared02.fact382 fact2848 Shared03.fact657
    («conditional_rule.product-cds-polish-clauses» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (WithTopology Bool ⊤)))

private theorem fact2850 : ¬(TopologyByExample.HasCountableDispersionSet (sp35)) :=
  propLogic157 _ _ _ fact2849 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2851 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact2850 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  have _h5985 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h5986 : Nonempty (sp71) := condition2836
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2855 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2856 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2857 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic159 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2858 : ¬(DiscreteTopology (sp35)) :=
  propLogic159 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2859 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic159 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic99 _ _ _ _ _ Shared01.fact651 Shared03.fact1180
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic158 _ _ _ Shared00.fact248 fact2861 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : CompactSpace (sp71) :=
  propLogic5 _ _ _ Shared01.fact651 Shared03.fact689 (fun _ _ ↦
    «conditional_rule.product-compact.forward» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : CompactSpace (sp35) :=
  propLogic158 _ _ _ Shared01.fact651 fact2863 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : ParacompactSpace (sp71) :=
  propLogic101 _ _ _ Shared01.fact651 Shared01.fact428
    («conditional_rule.product-compact-paracompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : ParacompactSpace (sp35) :=
  propLogic158 _ _ _ Shared00.fact264 fact2865 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2867 : T0Space (sp62) :=
  propLogic178 _ _ Shared01.fact657 Shared01.fact657 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : T1Space (sp62) :=
  propLogic178 _ _ Shared02.fact382 Shared02.fact382 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : T2Space (sp62) :=
  propLogic178 _ _ Shared02.fact381 Shared02.fact381 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : T25Space (sp62) :=
  propLogic178 _ _ Shared00.fact270 Shared00.fact270 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : TopologyByExample.FunctionallyHausdorffSpace (sp62) :=
  propLogic178 _ _ Shared00.fact254 Shared00.fact254 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2872 : RegularSpace (sp62) :=
  propLogic178 _ _ Shared00.fact266 Shared00.fact266 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2873 : CompletelyRegularSpace (sp62) :=
  propLogic178 _ _ Shared00.fact243 Shared00.fact243 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2874 : NormalSpace (sp62) :=
  propLogic178 _ _ Shared00.fact260 Shared00.fact260 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic179 _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2876 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2877 : ¬(PreconnectedSpace (sp62)) :=
  have _h6037 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6038 : Nonempty TopologyByExample.ContinuumCube := condition1493
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2878 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h6041 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6042 : Nonempty TopologyByExample.ContinuumCube := condition1493
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2879 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact2878 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2880 : LocallyConnectedSpace (sp62) :=
  propLogic178 _ _ Shared02.fact392 Shared02.fact392 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2881 : LocallyPathConnectedSpace (sp62) :=
  propLogic178 _ _ Shared02.fact391 Shared02.fact391 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2882 : TopologyByExample.LocallyArcConnectedSpace (sp62) :=
  propLogic178 _ _ Shared02.fact390 Shared02.fact390 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2883 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact2877 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2884 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2885 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic12 _ _ _ fact2868 fact2884 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2886 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h6059 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6060 : Nonempty TopologyByExample.ContinuumCube := condition1493
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2887 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2888 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2889 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2890 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic179 _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2891 : ¬(DiscreteTopology (sp62)) :=
  propLogic179 _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2892 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2893 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic179 _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2894 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic178 _ _ Shared00.fact248 Shared00.fact248 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2895 : CompactSpace (sp62) :=
  propLogic178 _ _ Shared01.fact651 Shared01.fact651 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2896 : ParacompactSpace (sp62) :=
  propLogic178 _ _ Shared00.fact264 Shared00.fact264 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2897 : ¬(T0Space (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact807
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2898 : ¬(T1Space (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact808
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2899 : ¬(T2Space (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact809
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2900 : ¬(T25Space (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2901 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2902 : ¬(RegularSpace (sp10)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2903 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2904 : NormalSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact260 Shared00.fact797
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2905 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared02.fact387
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2906 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact238
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2907 : PreconnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact245 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2908 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact244 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2909 : TopologyByExample.ArcConnectedSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared02.fact385 Shared00.fact768
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2910 : LocallyConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared02.fact392 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2911 : LocallyPathConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared02.fact391 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2912 : TopologyByExample.LocallyArcConnectedSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared02.fact390 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2913 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h6115 : Nontrivial TopologyByExample.ContinuumCube := condition2353
  propLogic69 _ _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact245 Shared00.fact777
    Shared00.fact786 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2914 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact2913 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2915 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact262
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2916 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact268
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2917 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact267
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2918 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact269
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2919 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact271
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2920 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared01.fact653
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2921 : ¬(DiscreteTopology (sp10)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2922 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact239
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2923 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact240
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2924 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact248 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2925 : CompactSpace (sp10) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared01.fact651 Shared00.fact769
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2926 : ParacompactSpace (sp10) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared00.fact782 Shared00.fact264 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2927 : T0Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact657 Shared01.fact658
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2928 : ¬(T1Space (sp7)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact659
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2929 : ¬(T2Space (sp7)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact660
    («conditional_rule.wedge-t2» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2930 : ¬(T25Space (sp7)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact664
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2931 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact638
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2932 : ¬(RegularSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact650
    («conditional_rule.wedge-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2933 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic71 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact634
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2934 : NormalSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact260 Shared01.fact647
    («conditional_rule.wedge-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2935 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared02.fact387
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2936 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact238
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2937 : PreconnectedSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact245 fact2280
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2938 : TopologyByExample.PathPreconnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact244 fact2282
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2939 : TopologyByExample.ArcConnectedSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared02.fact385 Shared01.fact628
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2940 : LocallyConnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared02.fact392 Shared01.fact644
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2941 : LocallyPathConnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared02.fact391 Shared01.fact645
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2942 : TopologyByExample.LocallyArcConnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared02.fact390 Shared01.fact641
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

private theorem fact2943 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))) :=
  propLogic62 _ _ Shared00.fact267 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2944 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h6178 : Nontrivial TopologyByExample.ContinuumCube := condition2353
  propLogic69 _ _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact245 fact2280 fact2943
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2945 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact2944 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2946 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact262
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2947 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact268
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2948 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact267
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2949 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact269
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2950 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact271
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2951 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact653
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2952 : ¬(DiscreteTopology (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2953 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact239
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2954 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact240
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2955 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact248 Shared01.fact636
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2956 : CompactSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared01.fact651 Shared01.fact629
    («conditional_rule.wedge-compact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2957 : ParacompactSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact384 Shared01.fact639 Shared00.fact264 Shared01.fact648
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2958 : ¬(CompletelyNormalSpace (sp71)) :=
  have _h6207 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ Shared02.fact387 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2959 : ¬(PerfectlyNormalSpace (sp71)) :=
  have _h6210 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ Shared00.fact238 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2960 : PreconnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact245 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2961 : TopologyByExample.PathPreconnectedSpace (sp71) :=
  propLogic5 _ _ _ Shared00.fact244 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.ContinuumCube)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2962 : TopologyByExample.ArcConnectedSpace (sp71) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared02.fact385 Shared00.fact268
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2963 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic167 _ _ _ fact2322 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2964 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact2963 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2965 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h6223 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6224 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact262 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2966 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  have _h6227 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6228 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2967 : ¬(TotallyDisconnectedSpace (sp71)) :=
  have _h6231 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6232 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2968 : ¬(TotallySeparatedSpace (sp71)) :=
  have _h6235 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6236 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2969 : ¬(ZeroDimensionalSpace (sp71)) :=
  have _h6239 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6240 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2970 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  have _h6243 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6244 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2971 : ¬(DiscreteTopology (sp71)) :=
  have _h6247 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ Shared00.fact251 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2972 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  have _h6250 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6251 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2973 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  have _h6254 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h6255 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2974 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.ContinuumCube) :=
  propLogic8 _ _ _ Shared00.fact244 Shared00.fact262 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2975 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic129 _ _ _ fact447 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2976 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic182 _ _ _ fact431 fact2778 («conditional_rule.open-extension-biconnected-reflection» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2977 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic62 _ _ fact1273 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2978 : TopologyByExample.StronglyConnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2979 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  have _h6268 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2980 : ¬(TotallyDisconnectedSpace (sp51)) :=
  have _h6271 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2981 : ¬(TotallySeparatedSpace (sp51)) :=
  have _h6274 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2982 : ¬(ZeroDimensionalSpace (sp51)) :=
  have _h6277 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2983 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic13 _ _ fact1279 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2984 : ¬(DiscreteTopology (sp51)) :=
  have _h6282 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2985 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  have _h6285 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2986 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  have _h6288 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2987 : ¬(PreconnectedSpace (OnePoint (ℕ))) :=
  propLogic38 _ _ _ fact2632 fact2634 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (OnePoint (ℕ))))

private theorem fact2988 : ¬(Subsingleton (OnePoint (ℕ))) :=
  propLogic1 _ _ fact2634 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (OnePoint
    (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2989 : ¬(TopologyByExample.PathPreconnectedSpace (OnePoint (ℕ))) :=
  propLogic2 _ _ _ fact2653 fact2988 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2990 : ¬(TopologyByExample.ArcConnectedSpace (OnePoint (ℕ))) :=
  propLogic8 _ _ _ fact2631 fact2988 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2991 : ¬(TopologyByExample.BiconnectedSpace (OnePoint (ℕ))) :=
  propLogic86 _ _ _ _ fact2648 fact2614 fact2988 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X := (OnePoint (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2992 : ¬(TopologyByExample.HasDispersionPoint (OnePoint (ℕ))) :=
  propLogic1 _ _ fact2991 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (OnePoint (ℕ))))

private theorem fact2993 : ¬(Finite (OnePoint (ℕ))) :=
  propLogic23 _ _ Shared03.fact670 («conditional_rule.one-point-compactification-finite» (X := (ℕ)))

private theorem fact2994 : ¬(TopologyByExample.ContainsBetaNat ℕ) :=
  propLogic219 _ _ Shared02.fact250 (fun _ ↦
    «conditional_rule.contains-beta-nat-implies-not-completely-normal» (X := (ℕ)))

private theorem fact2995 : ¬(TopologyByExample.ContainsBetaNat (OnePoint (ℕ))) :=
  propLogic28 _ _ fact2994
    («conditional_rule.one-point-compactification-contains-beta-nat-reflects» (X := (ℕ)))

private theorem fact2996 : ¬(TopologyByExample.FSpace (OnePoint (ℕ))) :=
  propLogic220 _ _ _ _ _ fact2648 fact2614 fact2993 fact2995 (fun _ _ _ h4 ↦
    «conditional_rule.f-space-compact-t2-infinite-implies-contains-beta-nat» (X := (OnePoint (ℕ)))
    (h4 := h4))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2997 : ¬(TopologyByExample.StronglyConnectedSpace (OnePoint (ℕ))) :=
  propLogic1 _ _ fact2996 (fun _ ↦ «conditional_rule.strongly-connected-implies-f-space» (X :=
    (OnePoint (ℕ))))
-- 000001000010000000000000000000: indiscrete-loop-blowup(corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness25 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact3, fact4, fact5, fact6, fact7,
    fact9, fact15, fact18, fact20, fact24, fact26, fact30, fact33, fact35, fact37, fact38, fact39,
    fact40, fact41, fact42, fact43, fact44, fact45, fact46, fact49, fact50, fact51, fact52, fact55,
    fact57⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises25 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CorkscrewDispersionTreeRudin)) = (fun i ↦ (1056 : Nat).testBit i.val) :=
  Core.mk_realises 1056 (dec_false fact3) (dec_false fact4) (dec_false fact5) (dec_false fact6)
    (dec_false fact7) (dec_true fact9) (dec_false fact15) (dec_false fact18) (dec_false fact20)
    (dec_false fact24) (dec_true fact26) (dec_false fact30) (dec_false fact33) (dec_false fact35)
    (dec_false fact37) (dec_false fact38) (dec_false fact39) (dec_false fact40) (dec_false fact41)
    (dec_false fact42) (dec_false fact43) (dec_false fact44) (dec_false fact45) (dec_false fact46)
    (dec_false fact49) (dec_false fact50) (dec_false fact51) (dec_false fact52) (dec_false fact55)
    (dec_false fact57)

/-- Existence of the indicated topological profile. -/
theorem existsRow25 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1056 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CorkscrewDispersionTreeRudin)),
    inferInstance, realises25⟩
-- 000001000011000000000000000000: indiscrete-tail-blowup( uniform-cone(
--   corkscrew-dispersion-tree-rudin))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness41 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) := ⟨fact59, fact60, fact64, fact65,
    fact66, fact68, fact70, fact72, fact74, fact76, fact78, fact62, fact63, fact80, fact82, fact83,
    fact84, fact85, fact86, fact87, fact88, fact89, fact90, fact91, fact94, fact95, fact96, fact98,
    fact100, fact102⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises41 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))) = (fun i ↦
    (3104 : Nat).testBit i.val) :=
  Core.mk_realises 3104 (dec_false fact59) (dec_false fact60) (dec_false fact64) (dec_false fact65)
    (dec_false fact66) (dec_true fact68) (dec_false fact70) (dec_false fact72) (dec_false fact74)
    (dec_false fact76) (dec_true fact78) (dec_true fact62) (dec_false fact63) (dec_false fact80)
    (dec_false fact82) (dec_false fact83) (dec_false fact84) (dec_false fact85) (dec_false fact86)
    (dec_false fact87) (dec_false fact88) (dec_false fact89) (dec_false fact90) (dec_false fact91)
    (dec_false fact94) (dec_false fact95) (dec_false fact96) (dec_false fact98) (dec_false fact100)
    (dec_false fact102)

/-- Existence of the indicated topological profile. -/
theorem existsRow41 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3104 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))), inferInstance, realises41⟩
-- 111000000011100000000000000000: uniform-cone(corkscrew-dispersion-tree-non-urysohn-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness52 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))) := ⟨fact106, fact107, fact108, fact110,
    fact112, fact114, fact116, fact124, fact126, fact128, fact130, fact129, fact131, fact137,
    fact139, fact140, fact142, fact143, fact144, fact146, fact150, fact151, fact152, fact153,
    fact149, fact148, fact155, fact156, fact158, fact160⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises52 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) = (fun i ↦ (7175 : Nat).testBit i.val) :=
  Core.mk_realises 7175 (dec_true fact106) (dec_true fact107) (dec_true fact108) (dec_false
    fact110) (dec_false fact112) (dec_false fact114) (dec_false fact116) (dec_false fact124)
    (dec_false fact126) (dec_false fact128) (dec_true fact130) (dec_true fact129) (dec_true
    fact131) (dec_false fact137) (dec_false fact139) (dec_false fact140) (dec_false fact142)
    (dec_false fact143) (dec_false fact144) (dec_false fact146) (dec_false fact150) (dec_false
    fact151) (dec_false fact152) (dec_false fact153) (dec_false fact149) (dec_false fact148)
    (dec_false fact155) (dec_false fact156) (dec_false fact158) (dec_false fact160)

/-- Existence of the indicated topological profile. -/
theorem existsRow52 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7175 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)), inferInstance,
    realises52⟩
-- 111100000011100000000000000000: uniform-cone(corkscrew-dispersion-tree-irregular-lattice-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness53 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) := ⟨fact165, fact166, fact167, fact168,
    fact172, fact174, fact176, fact183, fact185, fact187, fact189, fact188, fact190, fact194,
    fact196, fact197, fact199, fact200, fact201, fact203, fact207, fact208, fact209, fact210,
    fact206, fact205, fact212, fact213, fact215, fact217⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises53 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) = (fun i ↦ (7183 : Nat).testBit i.val) :=
  Core.mk_realises 7183 (dec_true fact165) (dec_true fact166) (dec_true fact167) (dec_true fact168)
    (dec_false fact172) (dec_false fact174) (dec_false fact176) (dec_false fact183) (dec_false
    fact185) (dec_false fact187) (dec_true fact189) (dec_true fact188) (dec_true fact190)
    (dec_false fact194) (dec_false fact196) (dec_false fact197) (dec_false fact199) (dec_false
    fact200) (dec_false fact201) (dec_false fact203) (dec_false fact207) (dec_false fact208)
    (dec_false fact209) (dec_false fact210) (dec_false fact206) (dec_false fact205) (dec_false
    fact212) (dec_false fact213) (dec_false fact215) (dec_false fact217)

/-- Existence of the indicated topological profile. -/
theorem existsRow53 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7183 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)), inferInstance,
    realises53⟩
-- 000001000011100000000000000000: indiscrete-loop-blowup( uniform-cone(
--   corkscrew-dispersion-tree-rudin))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness55 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))))) := ⟨fact218, fact219, fact220, fact221,
    fact222, fact223, fact224, fact225, fact226, fact227, fact228, fact229, fact231, fact232,
    fact233, fact234, fact235, fact236, fact237, fact238, fact239, fact240, fact241, fact242,
    fact244, fact245, fact246, fact247, fact248, fact249⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises55 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))) = (fun i ↦
    (7200 : Nat).testBit i.val) :=
  Core.mk_realises 7200 (dec_false fact218) (dec_false fact219) (dec_false fact220) (dec_false
    fact221) (dec_false fact222) (dec_true fact223) (dec_false fact224) (dec_false fact225)
    (dec_false fact226) (dec_false fact227) (dec_true fact228) (dec_true fact229) (dec_true
    fact231) (dec_false fact232) (dec_false fact233) (dec_false fact234) (dec_false fact235)
    (dec_false fact236) (dec_false fact237) (dec_false fact238) (dec_false fact239) (dec_false
    fact240) (dec_false fact241) (dec_false fact242) (dec_false fact244) (dec_false fact245)
    (dec_false fact246) (dec_false fact247) (dec_false fact248) (dec_false fact249)

/-- Existence of the indicated topological profile. -/
theorem existsRow55 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7200 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))), inferInstance, realises55⟩
-- 111101000011100000000000000000: uniform-cone(corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness56 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact250, fact251, fact254, fact255,
    fact256, fact67, fact69, fact71, fact73, fact75, fact77, fact61, fact230, fact79, fact81,
    fact257, fact258, fact259, fact260, fact262, fact266, fact267, fact268, fact269, fact265,
    fact264, fact271, fact97, fact99, fact101⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises56 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.CorkscrewDispersionTreeRudin)) = (fun i ↦ (7215 : Nat).testBit i.val) :=
  Core.mk_realises 7215 (dec_true fact250) (dec_true fact251) (dec_true fact254) (dec_true fact255)
    (dec_false fact256) (dec_true fact67) (dec_false fact69) (dec_false fact71) (dec_false fact73)
    (dec_false fact75) (dec_true fact77) (dec_true fact61) (dec_true fact230) (dec_false fact79)
    (dec_false fact81) (dec_false fact257) (dec_false fact258) (dec_false fact259) (dec_false
    fact260) (dec_false fact262) (dec_false fact266) (dec_false fact267) (dec_false fact268)
    (dec_false fact269) (dec_false fact265) (dec_false fact264) (dec_false fact271) (dec_false
    fact97) (dec_false fact99) (dec_false fact101)

/-- Existence of the indicated topological profile. -/
theorem existsRow56 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7215 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.CorkscrewDispersionTreeRudin)), inferInstance,
    realises56⟩
-- 111111000000010000000000000000: sum( deleted-bernstein-niemytzki-corkscrew, sum( closed-long-ray,
--   reals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness76 : (T0Space ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (T1Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (T2Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (T25Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧ (¬(NormalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ⊕ ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint
    TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))))) := ⟨fact276, fact278,
    fact280, fact284, fact286, fact289, fact291, fact294, fact296, fact298, fact302, fact303,
    fact304, fact308, fact310, fact312, fact313, fact318, fact319, fact317, fact322, fact324,
    fact326, fact329, fact330, fact333, fact335, fact337, fact339, fact340⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises76 : Core.studyRow ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((OnePoint TopologyByExample.LongRay) ⊕ (TopologyByExample.RealsContinuumPower))) = (fun i ↦
    (8255 : Nat).testBit i.val) :=
  Core.mk_realises 8255 (dec_true fact276) (dec_true fact278) (dec_true fact280) (dec_true fact284)
    (dec_true fact286) (dec_true fact289) (dec_false fact291) (dec_false fact294) (dec_false
    fact296) (dec_false fact298) (dec_false fact302) (dec_false fact303) (dec_false fact304)
    (dec_true fact308) (dec_false fact310) (dec_false fact312) (dec_false fact313) (dec_false
    fact318) (dec_false fact319) (dec_false fact317) (dec_false fact322) (dec_false fact324)
    (dec_false fact326) (dec_false fact329) (dec_false fact330) (dec_false fact333) (dec_false
    fact335) (dec_false fact337) (dec_false fact339) (dec_false fact340)

/-- Existence of the indicated topological profile. -/
theorem existsRow76 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8255 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((OnePoint TopologyByExample.LongRay)
    ⊕ (TopologyByExample.RealsContinuumPower))), inferInstance, realises76⟩
-- 111111000010010000000000000000: wedge( deleted-bernstein-niemytzki-corkscrew, product(
--   closed-long-ray, reals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness95 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))))) := ⟨fact344, fact346, fact348, fact350, fact352,
    fact354, fact355, fact356, fact357, fact358, fact360, fact363, fact365, fact367, fact369,
    fact371, fact375, fact376, fact379, fact380, fact381, fact382, fact383, fact384, fact385,
    fact386, fact387, fact389, fact390, fact391⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises95 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.RealsContinuumPower))) = (fun i ↦ (9279 : Nat).testBit i.val) :=
  Core.mk_realises 9279 (dec_true fact344) (dec_true fact346) (dec_true fact348) (dec_true fact350)
    (dec_true fact352) (dec_true fact354) (dec_false fact355) (dec_false fact356) (dec_false
    fact357) (dec_false fact358) (dec_true fact360) (dec_false fact363) (dec_false fact365)
    (dec_true fact367) (dec_false fact369) (dec_false fact371) (dec_false fact375) (dec_false
    fact376) (dec_false fact379) (dec_false fact380) (dec_false fact381) (dec_false fact382)
    (dec_false fact383) (dec_false fact384) (dec_false fact385) (dec_false fact386) (dec_false
    fact387) (dec_false fact389) (dec_false fact390) (dec_false fact391)

/-- Existence of the indicated topological profile. -/
theorem existsRow95 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9279 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.RealsContinuumPower))),
    inferInstance, realises95⟩
-- 100000010011010000000000000000: wedge( rudin-arc-space, wedge( open-extension(
--   cofinite-naturals), cone-lexicographic-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness112 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))))) := ⟨fact401, fact405, fact408, fact411,
    fact414, fact417, fact420, fact425, fact426, fact427, fact433, fact436, fact439, fact443,
    fact446, fact449, fact452, fact453, fact454, fact455, fact456, fact457, fact458, fact459,
    fact460, fact461, fact462, fact463, fact464, fact465⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises112 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))) = (fun i ↦ (11393 : Nat).testBit i.val) :=
  Core.mk_realises 11393 (dec_true fact401) (dec_false fact405) (dec_false fact408) (dec_false
    fact411) (dec_false fact414) (dec_false fact417) (dec_false fact420) (dec_true fact425)
    (dec_false fact426) (dec_false fact427) (dec_true fact433) (dec_true fact436) (dec_false
    fact439) (dec_true fact443) (dec_false fact446) (dec_false fact449) (dec_false fact452)
    (dec_false fact453) (dec_false fact454) (dec_false fact455) (dec_false fact456) (dec_false
    fact457) (dec_false fact458) (dec_false fact459) (dec_false fact460) (dec_false fact461)
    (dec_false fact462) (dec_false fact463) (dec_false fact464) (dec_false fact465)

/-- Existence of the indicated topological profile. -/
theorem existsRow112 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11393
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (CofiniteTopology ℕ))
    (TopologyByExample.ConeLexicographicSquare))), inferInstance, realises112⟩
-- 111111000011110000000000000000: wedge( deleted-bernstein-niemytzki-corkscrew, product(
--   cone-lexicographic-square, reals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness125 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))))) :=
    ⟨fact468, fact470, fact472, fact477, fact482, fact484, fact485, fact486, fact487, fact488,
    fact490, fact493, fact496, fact498, fact500, fact502, fact507, fact508, fact509, fact510,
    fact511, fact512, fact513, fact514, fact515, fact516, fact517, fact519, fact520, fact521⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises125 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))) = (fun
    i ↦ (15423 : Nat).testBit i.val) :=
  Core.mk_realises 15423 (dec_true fact468) (dec_true fact470) (dec_true fact472) (dec_true
    fact477) (dec_true fact482) (dec_true fact484) (dec_false fact485) (dec_false fact486)
    (dec_false fact487) (dec_false fact488) (dec_true fact490) (dec_true fact493) (dec_true
    fact496) (dec_true fact498) (dec_false fact500) (dec_false fact502) (dec_false fact507)
    (dec_false fact508) (dec_false fact509) (dec_false fact510) (dec_false fact511) (dec_false
    fact512) (dec_false fact513) (dec_false fact514) (dec_false fact515) (dec_false fact516)
    (dec_false fact517) (dec_false fact519) (dec_false fact520) (dec_false fact521)

/-- Existence of the indicated topological profile. -/
theorem existsRow125 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15423
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    ((TopologyByExample.ConeLexicographicSquare) × (TopologyByExample.RealsContinuumPower))),
    inferInstance, realises125⟩
-- 100000010011110000000000000000: wedge( rudin-arc-space, wedge( open-extension(
--   cone-lexicographic-square), cone-lexicographic-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness129 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))))) :=
    ⟨fact526, fact529, fact532, fact535, fact538, fact541, fact544, fact547, fact548, fact549,
    fact552, fact555, fact559, fact562, fact564, fact566, fact568, fact569, fact570, fact571,
    fact572, fact573, fact574, fact575, fact576, fact577, fact578, fact579, fact580, fact581⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises129 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.ConeLexicographicSquare))
    (TopologyByExample.ConeLexicographicSquare))) = (fun i ↦ (15489 : Nat).testBit i.val) :=
  Core.mk_realises 15489 (dec_true fact526) (dec_false fact529) (dec_false fact532) (dec_false
    fact535) (dec_false fact538) (dec_false fact541) (dec_false fact544) (dec_true fact547)
    (dec_false fact548) (dec_false fact549) (dec_true fact552) (dec_true fact555) (dec_true
    fact559) (dec_true fact562) (dec_false fact564) (dec_false fact566) (dec_false fact568)
    (dec_false fact569) (dec_false fact570) (dec_false fact571) (dec_false fact572) (dec_false
    fact573) (dec_false fact574) (dec_false fact575) (dec_false fact576) (dec_false fact577)
    (dec_false fact578) (dec_false fact579) (dec_false fact580) (dec_false fact581)

/-- Existence of the indicated topological profile. -/
theorem existsRow129 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15489
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.ConeLexicographicSquare)) (TopologyByExample.ConeLexicographicSquare))),
    inferInstance, realises129⟩
-- 111111000000011100000000000000: sum( deleted-bernstein-niemytzki-corkscrew, sum( butterfly-space,
--   reals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness177 : (T0Space ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (T1Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (T2Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (T25Space
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(NormalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))))) := ⟨fact583, fact585, fact587, fact589, fact591,
    fact593, fact594, fact595, fact596, fact597, fact600, fact601, fact602, fact604, fact606,
    fact608, fact609, fact611, fact612, fact610, fact613, fact614, fact615, fact616, fact617,
    fact618, fact619, fact621, fact622, fact623⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises177 : Core.studyRow ((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.RealsContinuumPower))) = (fun i ↦ (57407 :
    Nat).testBit i.val) :=
  Core.mk_realises 57407 (dec_true fact583) (dec_true fact585) (dec_true fact587) (dec_true
    fact589) (dec_true fact591) (dec_true fact593) (dec_false fact594) (dec_false fact595)
    (dec_false fact596) (dec_false fact597) (dec_false fact600) (dec_false fact601) (dec_false
    fact602) (dec_true fact604) (dec_true fact606) (dec_true fact608) (dec_false fact609)
    (dec_false fact611) (dec_false fact612) (dec_false fact610) (dec_false fact613) (dec_false
    fact614) (dec_false fact615) (dec_false fact616) (dec_false fact617) (dec_false fact618)
    (dec_false fact619) (dec_false fact621) (dec_false fact622) (dec_false fact623)

/-- Existence of the indicated topological profile. -/
theorem existsRow177 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57407
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted) ⊕ ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.RealsContinuumPower))), inferInstance, realises177⟩
-- 111111000011111100000000000000: wedge( deleted-bernstein-niemytzki-corkscrew,
--   reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness199 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)))) := ⟨fact624, fact625, fact626, fact627, fact628,
    fact629, fact630, fact631, fact632, fact633, fact634, fact635, fact636, fact637, fact638,
    fact639, fact643, fact644, fact645, fact646, fact647, fact648, fact649, fact650, fact651,
    fact652, fact653, fact654, fact655, fact656⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises199 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (64575 : Nat).testBit i.val) :=
  Core.mk_realises 64575 (dec_true fact624) (dec_true fact625) (dec_true fact626) (dec_true
    fact627) (dec_true fact628) (dec_true fact629) (dec_false fact630) (dec_false fact631)
    (dec_false fact632) (dec_false fact633) (dec_true fact634) (dec_true fact635) (dec_true
    fact636) (dec_true fact637) (dec_true fact638) (dec_true fact639) (dec_false fact643)
    (dec_false fact644) (dec_false fact645) (dec_false fact646) (dec_false fact647) (dec_false
    fact648) (dec_false fact649) (dec_false fact650) (dec_false fact651) (dec_false fact652)
    (dec_false fact653) (dec_false fact654) (dec_false fact655) (dec_false fact656)

/-- Existence of the indicated topological profile. -/
theorem existsRow199 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64575
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)
    (TopologyByExample.RealsContinuumPower)), inferInstance, realises199⟩
-- 111000000010000000100000000000: wedge( hewitt-condensed-rudin-arc,
--   corkscrew-dispersion-tree-non-urysohn)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness216 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))) := ⟨fact662, fact663, fact664, fact666,
    fact668, fact670, fact672, fact680, fact682, fact684, fact686, fact689, fact690, fact693,
    fact695, fact698, fact700, fact701, fact702, fact703, fact705, fact707, fact709, fact711,
    fact712, fact715, fact717, fact718, fact719, fact721⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises216 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.S1ClusterCT2NonUrysohnCM)) =
    (fun i ↦ (263175 : Nat).testBit i.val) :=
  Core.mk_realises 263175 (dec_true fact662) (dec_true fact663) (dec_true fact664) (dec_false
    fact666) (dec_false fact668) (dec_false fact670) (dec_false fact672) (dec_false fact680)
    (dec_false fact682) (dec_false fact684) (dec_true fact686) (dec_false fact689) (dec_false
    fact690) (dec_false fact693) (dec_false fact695) (dec_false fact698) (dec_false fact700)
    (dec_false fact701) (dec_true fact702) (dec_false fact703) (dec_false fact705) (dec_false
    fact707) (dec_false fact709) (dec_false fact711) (dec_false fact712) (dec_false fact715)
    (dec_false fact717) (dec_false fact718) (dec_false fact719) (dec_false fact721)

/-- Existence of the indicated topological profile. -/
theorem existsRow216 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263175
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)), inferInstance, realises216⟩
-- 000001000010000000100000000000: product(corkscrew-dispersion-tree-rudin, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness218 : (¬(T0Space ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology
    Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool
    ⊤)))) ∧ (¬(T2Space ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤))))
    ∧ (¬(T25Space ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧ (RegularSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology
    Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology
    Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool
    ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology
    Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool
    ⊤)))) := ⟨fact723, fact724, fact725, fact726, fact727, fact728, fact729, fact730, fact731,
    fact732, fact733, fact734, fact735, fact736, fact737, fact738, fact739, fact740, fact741,
    fact742, fact744, fact746, fact748, fact750, fact752, fact753, fact754, fact755, fact756,
    fact757⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises218 : Core.studyRow ((TopologyByExample.CorkscrewDispersionTreeRudin) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (263200 : Nat).testBit i.val) :=
  Core.mk_realises 263200 (dec_false fact723) (dec_false fact724) (dec_false fact725) (dec_false
    fact726) (dec_false fact727) (dec_true fact728) (dec_false fact729) (dec_false fact730)
    (dec_false fact731) (dec_false fact732) (dec_true fact733) (dec_false fact734) (dec_false
    fact735) (dec_false fact736) (dec_false fact737) (dec_false fact738) (dec_false fact739)
    (dec_false fact740) (dec_true fact741) (dec_false fact742) (dec_false fact744) (dec_false
    fact746) (dec_false fact748) (dec_false fact750) (dec_false fact752) (dec_false fact753)
    (dec_false fact754) (dec_false fact755) (dec_false fact756) (dec_false fact757)

/-- Existence of the indicated topological profile. -/
theorem existsRow218 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (263200
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CorkscrewDispersionTreeRudin) × (WithTopology Bool ⊤)), inferInstance,
    realises218⟩
-- 100000000010000011100000000000: wedge(sierpinski-space, corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness295 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin))))
    ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact758, fact759, fact760, fact761,
    fact762, fact763, fact764, fact765, fact766, fact767, fact768, fact769, fact770, fact771,
    fact772, fact774, fact776, fact775, fact777, fact778, fact779, fact780, fact781, fact782,
    fact783, fact784, fact785, fact786, fact787, fact788⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises295 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CorkscrewDispersionTreeRudin)) = (fun i ↦ (459777 : Nat).testBit i.val) :=
  Core.mk_realises 459777 (dec_true fact758) (dec_false fact759) (dec_false fact760) (dec_false
    fact761) (dec_false fact762) (dec_false fact763) (dec_false fact764) (dec_false fact765)
    (dec_false fact766) (dec_false fact767) (dec_true fact768) (dec_false fact769) (dec_false
    fact770) (dec_false fact771) (dec_false fact772) (dec_false fact774) (dec_true fact776)
    (dec_true fact775) (dec_true fact777) (dec_false fact778) (dec_false fact779) (dec_false
    fact780) (dec_false fact781) (dec_false fact782) (dec_false fact783) (dec_false fact784)
    (dec_false fact785) (dec_false fact786) (dec_false fact787) (dec_false fact788)

/-- Existence of the indicated topological profile. -/
theorem existsRow295 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (459777
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CorkscrewDispersionTreeRudin)),
    inferInstance, realises295⟩
-- 111100000010000000010000000000: wedge( bernstein-connected-set,
--   corkscrew-dispersion-tree-irregular-lattice-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness308 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))))
    := ⟨fact790, fact791, fact792, fact793, fact794, fact795, fact796, fact797, fact798, fact799,
    fact801, fact802, fact803, fact804, fact805, fact806, fact808, fact809, fact810, fact812,
    fact813, fact814, fact815, fact816, fact817, fact818, fact819, fact820, fact821, fact822⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises308 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) =
    (fun i ↦ (525327 : Nat).testBit i.val) :=
  Core.mk_realises 525327 (dec_true fact790) (dec_true fact791) (dec_true fact792) (dec_true
    fact793) (dec_false fact794) (dec_false fact795) (dec_false fact796) (dec_false fact797)
    (dec_false fact798) (dec_false fact799) (dec_true fact801) (dec_false fact802) (dec_false
    fact803) (dec_false fact804) (dec_false fact805) (dec_false fact806) (dec_false fact808)
    (dec_false fact809) (dec_false fact810) (dec_true fact812) (dec_false fact813) (dec_false
    fact814) (dec_false fact815) (dec_false fact816) (dec_false fact817) (dec_false fact818)
    (dec_false fact819) (dec_false fact820) (dec_false fact821) (dec_false fact822)

/-- Existence of the indicated topological profile. -/
theorem existsRow308 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525327
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)), inferInstance, realises308⟩
-- 111111000000010000010000000000: sum(deleted-corkscrew-bernstein-space, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness320 : (T0Space ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (T2Space ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T25Space
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (RegularSpace ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)))
    ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact826, fact827, fact831, fact832, fact833,
    fact835, fact837, fact840, fact842, fact844, fact847, fact848, fact849, fact851, fact855,
    fact857, fact858, fact859, fact860, fact861, fact864, fact866, fact868, fact870, fact871,
    fact874, fact876, fact877, fact879, fact880⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises320 : Core.studyRow ((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (532543 : Nat).testBit i.val) :=
  Core.mk_realises 532543 (dec_true fact826) (dec_true fact827) (dec_true fact831) (dec_true
    fact832) (dec_true fact833) (dec_true fact835) (dec_false fact837) (dec_false fact840)
    (dec_false fact842) (dec_false fact844) (dec_false fact847) (dec_false fact848) (dec_false
    fact849) (dec_true fact851) (dec_false fact855) (dec_false fact857) (dec_false fact858)
    (dec_false fact859) (dec_false fact860) (dec_true fact861) (dec_false fact864) (dec_false
    fact866) (dec_false fact868) (dec_false fact870) (dec_false fact871) (dec_false fact874)
    (dec_false fact876) (dec_false fact877) (dec_false fact879) (dec_false fact880)

/-- Existence of the indicated topological profile. -/
theorem existsRow320 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (532543
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.DeletedCorkscrewBernsteinSpace) ⊕ (TopologyByExample.RudinBernsteinSpace)),
    inferInstance, realises320⟩
-- 111111000010010000010000000000: wedge(deleted-corkscrew-bernstein-space, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness329 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.DeletedCorkscrewBernsteinSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace))))
    := ⟨fact882, fact883, fact884, fact885, fact886, fact887, fact888, fact889, fact890, fact891,
    fact892, fact895, fact897, fact898, fact899, fact900, fact903, fact904, fact906, fact907,
    fact908, fact909, fact910, fact911, fact912, fact913, fact914, fact915, fact916, fact917⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises329 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DeletedCorkscrewBernsteinSpace) (TopologyByExample.RudinBernsteinSpace)) =
    (fun i ↦ (533567 : Nat).testBit i.val) :=
  Core.mk_realises 533567 (dec_true fact882) (dec_true fact883) (dec_true fact884) (dec_true
    fact885) (dec_true fact886) (dec_true fact887) (dec_false fact888) (dec_false fact889)
    (dec_false fact890) (dec_false fact891) (dec_true fact892) (dec_false fact895) (dec_false
    fact897) (dec_true fact898) (dec_false fact899) (dec_false fact900) (dec_false fact903)
    (dec_false fact904) (dec_false fact906) (dec_true fact907) (dec_false fact908) (dec_false
    fact909) (dec_false fact910) (dec_false fact911) (dec_false fact912) (dec_false fact913)
    (dec_false fact914) (dec_false fact915) (dec_false fact916) (dec_false fact917)

/-- Existence of the indicated topological profile. -/
theorem existsRow329 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533567
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.DeletedCorkscrewBernsteinSpace)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises329⟩
-- 111100000010000011010000000000: wedge( knaster-kuratowski-fan,
--   corkscrew-dispersion-tree-irregular-lattice-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness344 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)))) := ⟨fact918, fact919, fact920, fact921,
    fact922, fact923, fact924, fact925, fact926, fact927, fact928, fact931, fact932, fact933,
    fact934, fact937, fact939, fact938, fact940, fact941, fact943, fact945, fact947, fact949,
    fact950, fact951, fact952, fact953, fact954, fact955⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises344 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) =
    (fun i ↦ (721935 : Nat).testBit i.val) :=
  Core.mk_realises 721935 (dec_true fact918) (dec_true fact919) (dec_true fact920) (dec_true
    fact921) (dec_false fact922) (dec_false fact923) (dec_false fact924) (dec_false fact925)
    (dec_false fact926) (dec_false fact927) (dec_true fact928) (dec_false fact931) (dec_false
    fact932) (dec_false fact933) (dec_false fact934) (dec_false fact937) (dec_true fact939)
    (dec_true fact938) (dec_false fact940) (dec_true fact941) (dec_false fact943) (dec_false
    fact945) (dec_false fact947) (dec_false fact949) (dec_false fact950) (dec_false fact951)
    (dec_false fact952) (dec_false fact953) (dec_false fact954) (dec_false fact955)

/-- Existence of the indicated topological profile. -/
theorem existsRow344 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (721935
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.S1ClusterCUrysohnNonRegNonCM)), inferInstance, realises344⟩
-- 111101000010000011010000000000: wedge(knaster-kuratowski-fan, corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness346 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact956, fact957, fact958, fact959,
    fact960, fact961, fact962, fact963, fact964, fact965, fact966, fact967, fact968, fact969,
    fact970, fact971, fact973, fact972, fact974, fact975, fact976, fact977, fact978, fact979,
    fact980, fact981, fact982, fact983, fact984, fact985⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises346 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.CorkscrewDispersionTreeRudin)) =
    (fun i ↦ (721967 : Nat).testBit i.val) :=
  Core.mk_realises 721967 (dec_true fact956) (dec_true fact957) (dec_true fact958) (dec_true
    fact959) (dec_false fact960) (dec_true fact961) (dec_false fact962) (dec_false fact963)
    (dec_false fact964) (dec_false fact965) (dec_true fact966) (dec_false fact967) (dec_false
    fact968) (dec_false fact969) (dec_false fact970) (dec_false fact971) (dec_true fact973)
    (dec_true fact972) (dec_false fact974) (dec_true fact975) (dec_false fact976) (dec_false
    fact977) (dec_false fact978) (dec_false fact979) (dec_false fact980) (dec_false fact981)
    (dec_false fact982) (dec_false fact983) (dec_false fact984) (dec_false fact985)

/-- Existence of the indicated topological profile. -/
theorem existsRow346 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (721967
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.CorkscrewDispersionTreeRudin)), inferInstance, realises346⟩
-- 111000000010000000110000000000: wedge(kirch-space, corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness352 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact986, fact987, fact988, fact989,
    fact990, fact991, fact992, fact993, fact994, fact995, fact996, fact997, fact998, fact999,
    fact1000, fact1001, fact1003, fact1004, fact1005, fact1006, fact1007, fact1008, fact1009,
    fact1010, fact1011, fact1012, fact1013, fact1014, fact1015, fact1016⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises352 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CorkscrewDispersionTreeRudin)) = (fun i ↦
    (787463 : Nat).testBit i.val) :=
  Core.mk_realises 787463 (dec_true fact986) (dec_true fact987) (dec_true fact988) (dec_false
    fact989) (dec_false fact990) (dec_false fact991) (dec_false fact992) (dec_false fact993)
    (dec_false fact994) (dec_false fact995) (dec_true fact996) (dec_false fact997) (dec_false
    fact998) (dec_false fact999) (dec_false fact1000) (dec_false fact1001) (dec_false fact1003)
    (dec_false fact1004) (dec_true fact1005) (dec_true fact1006) (dec_false fact1007) (dec_false
    fact1008) (dec_false fact1009) (dec_false fact1010) (dec_false fact1011) (dec_false fact1012)
    (dec_false fact1013) (dec_false fact1014) (dec_false fact1015) (dec_false fact1016)

/-- Existence of the indicated topological profile. -/
theorem existsRow352 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (787463
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.CorkscrewDispersionTreeRudin)), inferInstance, realises352⟩
-- 111101000010000000110000000000: wedge(hewitt-bernstein-tpd, corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness354 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeRudin)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeRudin)))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact1017, fact1018, fact1019, fact1020,
    fact1021, fact1022, fact1023, fact1024, fact1025, fact1026, fact1027, fact1028, fact1029,
    fact1030, fact1031, fact1032, fact1033, fact1034, fact1035, fact1036, fact1037, fact1038,
    fact1039, fact1040, fact1041, fact1042, fact1043, fact1044, fact1045, fact1046⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises354 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.CorkscrewDispersionTreeRudin))
    = (fun i ↦ (787503 : Nat).testBit i.val) :=
  Core.mk_realises 787503 (dec_true fact1017) (dec_true fact1018) (dec_true fact1019) (dec_true
    fact1020) (dec_false fact1021) (dec_true fact1022) (dec_false fact1023) (dec_false fact1024)
    (dec_false fact1025) (dec_false fact1026) (dec_true fact1027) (dec_false fact1028) (dec_false
    fact1029) (dec_false fact1030) (dec_false fact1031) (dec_false fact1032) (dec_false fact1033)
    (dec_false fact1034) (dec_true fact1035) (dec_true fact1036) (dec_false fact1037) (dec_false
    fact1038) (dec_false fact1039) (dec_false fact1040) (dec_false fact1041) (dec_false fact1042)
    (dec_false fact1043) (dec_false fact1044) (dec_false fact1045) (dec_false fact1046)

/-- Existence of the indicated topological profile. -/
theorem existsRow354 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (787503
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.CorkscrewDispersionTreeRudin)), inferInstance, realises354⟩
-- 110000000010000011110000000000: wedge(dispersion-cantor-chain, corkscrew-dispersion-tree-rudin)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness364 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)))) := ⟨fact1047, fact1048, fact1049, fact1050,
    fact1051, fact1052, fact1053, fact1054, fact1055, fact1056, fact1057, fact1058, fact1059,
    fact1060, fact1061, fact1062, fact1064, fact1063, fact1065, fact1066, fact1067, fact1068,
    fact1069, fact1070, fact1071, fact1072, fact1073, fact1074, fact1075, fact1076⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises364 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.DispersionCantorChain) (TopologyByExample.CorkscrewDispersionTreeRudin)) =
    (fun i ↦ (984067 : Nat).testBit i.val) :=
  Core.mk_realises 984067 (dec_true fact1047) (dec_true fact1048) (dec_false fact1049) (dec_false
    fact1050) (dec_false fact1051) (dec_false fact1052) (dec_false fact1053) (dec_false fact1054)
    (dec_false fact1055) (dec_false fact1056) (dec_true fact1057) (dec_false fact1058) (dec_false
    fact1059) (dec_false fact1060) (dec_false fact1061) (dec_false fact1062) (dec_true fact1064)
    (dec_true fact1063) (dec_true fact1065) (dec_true fact1066) (dec_false fact1067) (dec_false
    fact1068) (dec_false fact1069) (dec_false fact1070) (dec_false fact1071) (dec_false fact1072)
    (dec_false fact1073) (dec_false fact1074) (dec_false fact1075) (dec_false fact1076)

/-- Existence of the indicated topological profile. -/
theorem existsRow364 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (984067
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.DispersionCantorChain)
    (TopologyByExample.CorkscrewDispersionTreeRudin)), inferInstance, realises364⟩
-- 111000000010000011110000000000: corkscrew-dispersion-tree-non-urysohn-rudin

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness365 : (T0Space TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧ (T1Space
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧ (T2Space
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧ (¬(T25Space
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM))
    ∧ (¬(RegularSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(NormalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (PreconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(DiscreteTopology TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(CompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) ∧ (¬(ParacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM)) := ⟨fact105, fact104, fact103, fact109,
    fact111, fact113, fact115, fact123, fact125, fact127, fact1077, fact1079, fact1078, fact136,
    fact138, fact1081, fact133, fact132, fact117, fact1082, fact1083, fact1084, fact1085, fact1086,
    fact1080, fact147, fact154, fact119, fact157, fact159⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises365 : Core.studyRow (TopologyByExample.S1ClusterCT2NonUrysohnNonCM) = (fun i ↦
    (984071 : Nat).testBit i.val) :=
  Core.mk_realises 984071 (dec_true fact105) (dec_true fact104) (dec_true fact103) (dec_false
    fact109) (dec_false fact111) (dec_false fact113) (dec_false fact115) (dec_false fact123)
    (dec_false fact125) (dec_false fact127) (dec_true fact1077) (dec_false fact1079) (dec_false
    fact1078) (dec_false fact136) (dec_false fact138) (dec_false fact1081) (dec_true fact133)
    (dec_true fact132) (dec_true fact117) (dec_true fact1082) (dec_false fact1083) (dec_false
    fact1084) (dec_false fact1085) (dec_false fact1086) (dec_false fact1080) (dec_false fact147)
    (dec_false fact154) (dec_false fact119) (dec_false fact157) (dec_false fact159)

/-- Existence of the indicated topological profile. -/
theorem existsRow365 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (984071
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.S1ClusterCT2NonUrysohnNonCM), inferInstance, realises365⟩
-- 111100000010000011110000000000: corkscrew-dispersion-tree-irregular-lattice-rudin

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness366 : (T0Space TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧ (T1Space
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧ (T2Space
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧ (T25Space
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(RegularSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(NormalSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (PreconnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧
    (TopologyByExample.HasDispersionPoint TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(DiscreteTopology TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM))
    ∧ (¬(CompactSpace TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) ∧ (¬(ParacompactSpace
    TopologyByExample.S1ClusterCUrysohnNonRegNonCM)) := ⟨fact164, fact163, fact162, fact161,
    fact171, fact173, fact175, fact182, fact184, fact186, fact800, fact930, fact929, fact193,
    fact195, fact936, fact192, fact191, fact169, fact811, fact942, fact944, fact946, fact948,
    fact935, fact204, fact211, fact178, fact214, fact216⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises366 : Core.studyRow (TopologyByExample.S1ClusterCUrysohnNonRegNonCM) = (fun i ↦
    (984079 : Nat).testBit i.val) :=
  Core.mk_realises 984079 (dec_true fact164) (dec_true fact163) (dec_true fact162) (dec_true
    fact161) (dec_false fact171) (dec_false fact173) (dec_false fact175) (dec_false fact182)
    (dec_false fact184) (dec_false fact186) (dec_true fact800) (dec_false fact930) (dec_false
    fact929) (dec_false fact193) (dec_false fact195) (dec_false fact936) (dec_true fact192)
    (dec_true fact191) (dec_true fact169) (dec_true fact811) (dec_false fact942) (dec_false
    fact944) (dec_false fact946) (dec_false fact948) (dec_false fact935) (dec_false fact204)
    (dec_false fact211) (dec_false fact178) (dec_false fact214) (dec_false fact216)

/-- Existence of the indicated topological profile. -/
theorem existsRow366 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (984079
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.S1ClusterCUrysohnNonRegNonCM), inferInstance, realises366⟩
-- 111101000010000011110000000000: corkscrew-dispersion-tree-rudin

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness367 : (T0Space TopologyByExample.CorkscrewDispersionTreeRudin) ∧ (T1Space
    TopologyByExample.CorkscrewDispersionTreeRudin) ∧ (T2Space
    TopologyByExample.CorkscrewDispersionTreeRudin) ∧ (T25Space
    TopologyByExample.CorkscrewDispersionTreeRudin) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (RegularSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(NormalSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (PreconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin) ∧
    (TopologyByExample.HasDispersionPoint TopologyByExample.CorkscrewDispersionTreeRudin) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(DiscreteTopology TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.CorkscrewDispersionTreeRudin))
    ∧ (¬(CompactSpace TopologyByExample.CorkscrewDispersionTreeRudin)) ∧ (¬(ParacompactSpace
    TopologyByExample.CorkscrewDispersionTreeRudin)) := ⟨fact10, fact0, fact253, fact252, fact13,
    fact8, fact14, fact17, fact19, fact23, fact25, fact29, fact32, fact34, fact36, fact773, fact31,
    fact27, fact11, fact28, fact743, fact745, fact747, fact749, fact751, fact263, fact270, fact21,
    fact54, fact56⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises367 : Core.studyRow (TopologyByExample.CorkscrewDispersionTreeRudin) = (fun i ↦
    (984111 : Nat).testBit i.val) :=
  Core.mk_realises 984111 (dec_true fact10) (dec_true fact0) (dec_true fact253) (dec_true fact252)
    (dec_false fact13) (dec_true fact8) (dec_false fact14) (dec_false fact17) (dec_false fact19)
    (dec_false fact23) (dec_true fact25) (dec_false fact29) (dec_false fact32) (dec_false fact34)
    (dec_false fact36) (dec_false fact773) (dec_true fact31) (dec_true fact27) (dec_true fact11)
    (dec_true fact28) (dec_false fact743) (dec_false fact745) (dec_false fact747) (dec_false
    fact749) (dec_false fact751) (dec_false fact263) (dec_false fact270) (dec_false fact21)
    (dec_false fact54) (dec_false fact56)

/-- Existence of the indicated topological profile. -/
theorem existsRow367 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (984111
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CorkscrewDispersionTreeRudin), inferInstance, realises367⟩
-- 111111100000000000011100000000: sum(complete-erdos-space, naturals-continuum-power)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03
