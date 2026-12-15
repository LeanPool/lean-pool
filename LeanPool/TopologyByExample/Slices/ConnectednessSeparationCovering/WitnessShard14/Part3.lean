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
import LeanPool.TopologyByExample.Spaces.ArensPlane
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneInterval
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneNatTail
public import LeanPool.TopologyByExample.Spaces.ScottArensBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.ScottArensSquare
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonCovering
public import LeanPool.TopologyByExample.Spaces.SolomonFamilies
public import LeanPool.TopologyByExample.Spaces.SolomonScattered
public import LeanPool.TopologyByExample.Spaces.SolomonVariant
public import LeanPool.TopologyByExample.Spaces.SolomonVariantDouble
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.SplitOriginHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.StationaryGraphQuotients
public import LeanPool.TopologyByExample.Spaces.SwingleProfiles
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard14.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : NormalSpace (sp74) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact216 Shared01.fact1021
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : CompletelyNormalSpace (sp74) :=
  propLogic185 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact178 Shared01.fact1015
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(PerfectlyNormalSpace (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : PreconnectedSpace (sp74) :=
  propLogic185 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact182 Shared01.fact1020
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : TopologyByExample.PathPreconnectedSpace (sp74) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact181 Shared01.fact1019
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : LocallyConnectedSpace (sp74) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact207 Shared01.fact1024
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : LocallyPathConnectedSpace (sp74) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact206 Shared01.fact1023
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1031
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic8 _ _ _ fact2284 fact2289 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic8 _ _ _ fact2286 fact2289 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared00.fact962
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TotallyDisconnectedSpace (sp74)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared00.fact961
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TotallySeparatedSpace (sp74)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared00.fact963
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(ZeroDimensionalSpace (sp74)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact237
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic186 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact79
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(DiscreteTopology (sp74)) :=
  propLogic187 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact191
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1013
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1014
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic185 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact188 Shared01.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : ¬(CompactSpace (sp74)) :=
  propLogic187 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ParacompactSpace (sp74) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact221 Shared01.fact1032
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact79 Shared03.fact1109
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(T1Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact1110
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(T2Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact52
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(T25Space (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact83
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact65
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(RegularSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact77
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact57
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(NormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact51
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact55
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact76
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact58 Shared03.fact1100
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact68 Shared03.fact1099
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact43 Shared03.fact1097
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : LocallyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact75 Shared03.fact1107
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : LocallyPathConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact74 Shared03.fact1106
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.CofiniteRealChain))
    (Y := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact1105
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h4866 : Nontrivial TopologyByExample.SierpinskiCircle := condition1660
  propLogic69 _ _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact58 Shared03.fact1100
    Shared03.fact72 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact2319 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 fact780
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact81
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact80
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact82
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact61
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact78
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact62
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact53
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact54
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact59 Shared03.fact1103
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.CofiniteRealChain)) (Y
    := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(CompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact44
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ParacompactSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact67 Shared03.fact1104 Shared03.fact45 Shared03.fact1108
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteRealChain)) (Y :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : T0Space (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1109 Shared03.fact38
    («conditional_rule.wedge-t0» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(T1Space (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1110
    («conditional_rule.wedge-t1» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(T2Space (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact1785 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(T25Space (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact1787
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact1789
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(RegularSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact1647
    («conditional_rule.wedge-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic187 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact1649
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : NormalSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact770 Shared03.fact17
    («conditional_rule.wedge-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : CompletelyNormalSpace (sp30) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact769 Shared03.fact14
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(PerfectlyNormalSpace TopologyByExample.SierpinskiCircle) :=
  propLogic0 _ _ fact1646 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 fact2342
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : PreconnectedSpace (sp30) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1100 Shared03.fact20
    («conditional_rule.wedge-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : TopologyByExample.PathPreconnectedSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1099 Shared03.fact1
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : TopologyByExample.ArcConnectedSpace (sp30) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1097 Shared03.fact3
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : LocallyConnectedSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1107 Shared03.fact33
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : LocallyPathConnectedSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1106 Shared03.fact32
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic186 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1105
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  have _h4929 : Nontrivial TopologyByExample.SierpinskiCircle := condition1660
  propLogic110 _ _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1100 Shared03.fact20
    Shared03.fact30 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact2350 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact37
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact40
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.SierpinskiCircle))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact39
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact41
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact42
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact35
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(DiscreteTopology (sp30)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact5
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic191 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact10
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact11
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic185 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1103 Shared03.fact22
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(CompactSpace (sp30)) :=
  propLogic192 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact7
    («conditional_rule.wedge-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ParacompactSpace (sp30) :=
  propLogic184 _ _ _ _ _ Shared03.fact1104 Shared03.fact29 Shared03.fact1108 Shared03.fact34
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : T0Space (sp54) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1003 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(T1Space (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(T2Space (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(T25Space (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(RegularSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : NormalSpace (sp54) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1021 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : CompletelyNormalSpace (sp54) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1015 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : PreconnectedSpace (sp54) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1020 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : TopologyByExample.PathPreconnectedSpace (sp54) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1019 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(LocallyConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1031
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic8 _ _ _ fact2375 fact2380 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp54)))

private theorem fact2382 : ¬(TopologyByExample.UltraconnectedSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared00.fact1065
    («conditional_rule.wedge-ultraconnected» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic141 _ _ _ _ fact2375 fact2378 fact2382 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp54)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1035
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1037
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1039
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared00.fact1059
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(DiscreteTopology (sp54)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1026
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1013
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1014
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1025 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : CompactSpace (sp54) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1012 Shared03.fact378
    («conditional_rule.wedge-compact» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ParacompactSpace (sp54) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 Shared03.fact373 Shared01.fact1032 Shared03.fact394
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(T0Space (sp39)) :=
  propLogic97 _ _ _ Shared01.fact342 («conditional_rule.sum-t0» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(T1Space (sp39)) :=
  propLogic97 _ _ _ Shared01.fact343 («conditional_rule.sum-t1» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(T2Space (sp39)) :=
  propLogic97 _ _ _ Shared01.fact344 («conditional_rule.sum-t2» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(T25Space (sp39)) :=
  propLogic97 _ _ _ Shared01.fact345 («conditional_rule.sum-urysohn» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact346 («conditional_rule.sum-functionally-hausdorff» (X := (Prop))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : ¬(RegularSpace (sp39)) :=
  propLogic100 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic100 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : NormalSpace (sp39) :=
  propLogic138 _ _ _ Shared01.fact1021 Shared01.fact354 («conditional_rule.sum-normal» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : CompletelyNormalSpace (sp39) :=
  propLogic138 _ _ _ Shared01.fact1015 Shared01.fact327 («conditional_rule.sum-completely-normal»
    (X := (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact351 («conditional_rule.sum-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

private theorem condition2405 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := by
  have h5041 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := inferInstance
  exact h5041

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(PreconnectedSpace (sp39)) :=
  have _h5040 : Nonempty Prop := condition2157
  have _h5042 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := condition2405
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h5045 : Nonempty Prop := condition2157
  have _h5046 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := condition2405
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact2407 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : LocallyConnectedSpace (sp39) :=
  propLogic138 _ _ _ Shared01.fact1024 Shared01.fact320 («conditional_rule.sum-locally-connected»
    (X := (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact322 («conditional_rule.sum-locally-path-connected» (X := (Prop))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact348 («conditional_rule.sum-locally-arc-connected» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact2406 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic8 _ _ _ fact2409 fact2407 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h5061 : Nonempty Prop := condition2157
  have _h5062 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) := condition2405
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact363 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact364 («conditional_rule.sum-totally-disconnected» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact365 («conditional_rule.sum-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact340 («conditional_rule.sum-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact361 («conditional_rule.sum-scattered» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(DiscreteTopology (sp39)) :=
  propLogic97 _ _ _ Shared01.fact341 («conditional_rule.sum-discrete» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact352 («conditional_rule.sum-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic97 _ _ _ Shared01.fact323 («conditional_rule.sum-completely-metrizable» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic138 _ _ _ Shared01.fact1025 Shared01.fact339
    («conditional_rule.sum-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : CompactSpace (sp39) :=
  propLogic138 _ _ _ Shared01.fact1012 Shared01.fact318 («conditional_rule.sum-compact» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ParacompactSpace (sp39) :=
  propLogic138 _ _ _ Shared01.fact1032 Shared01.fact356 («conditional_rule.sum-paracompact» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : T0Space (sp73) :=
  propLogic138 _ _ _ Shared03.fact941 Shared01.fact1003 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(T1Space (sp73)) :=
  propLogic97 _ _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(T2Space (sp73)) :=
  propLogic97 _ _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(T25Space (sp73)) :=
  propLogic97 _ _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic97 _ _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(RegularSpace (sp73)) :=
  propLogic97 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic97 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : NormalSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact468 Shared01.fact1021 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : CompletelyNormalSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact429 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(PreconnectedSpace (sp73)) :=
  have _h5107 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition330
  have _h5108 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h5111 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition330
  have _h5112 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact2437 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : LocallyConnectedSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact1024 («conditional_rule.sum-locally-connected»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : ¬(LocallyPathConnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact2436 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic8 _ _ _ fact2439 fact2437 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h5127 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition330
  have _h5128 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(DiscreteTopology (sp73)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact445 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : CompactSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact442 Shared01.fact1012 («conditional_rule.sum-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ParacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared02.fact504 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : T0Space (sp43) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact941 Shared01.fact1003
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(T1Space (sp43)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(T2Space (sp43)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(T25Space (sp43)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(RegularSpace (sp43)) :=
  propLogic154 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : NormalSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact468 Shared01.fact1021
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : CompletelyNormalSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact429 Shared01.fact1015
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : PreconnectedSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact437 Shared01.fact1020
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : TopologyByExample.PathPreconnectedSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact455 Shared01.fact1019
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic155 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : LocallyConnectedSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact417 Shared01.fact1024
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic8 _ _ _ fact2467 fact2472 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic8 _ _ _ fact2469 fact2470 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(DiscreteTopology (sp43)) :=
  propLogic156 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic153 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic156 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact445 Shared01.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : CompactSpace (sp43) :=
  propLogic152 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared03.fact442 Shared01.fact1012
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ParacompactSpace (sp43) :=
  propLogic151 _ _ _ _ _ Shared03.fact408 Shared01.fact1029 Shared02.fact504 Shared01.fact1032
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(T0Space (sp77)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(T1Space (sp77)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(T2Space (sp77)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(T25Space (sp77)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(RegularSpace (sp77)) :=
  propLogic93 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (WithTopology Bool ⊤))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(CompletelyRegularSpace (sp77)) :=
  propLogic93 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : NormalSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact696 Shared01.fact1021 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : CompletelyNormalSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact676 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic93 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(PreconnectedSpace (sp77)) :=
  have _h5233 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h5234 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h5237 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h5238 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact2497 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : LocallyConnectedSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact631 Shared01.fact1024 («conditional_rule.sum-locally-connected»
    (X := (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : LocallyPathConnectedSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact630 Shared01.fact1023
    («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp77)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact2496 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic8 _ _ _ fact2499 fact2497 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h5253 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h5254 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : ¬(TotallyDisconnectedSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TotallySeparatedSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(ZeroDimensionalSpace (sp77)) :=
  propLogic93 _ _ _ Shared01.fact1039 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologyByExample.ScatteredSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(DiscreteTopology (sp77)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact1180 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : CompactSpace (sp77) :=
  propLogic137 _ _ _ Shared03.fact689 Shared01.fact1012 («conditional_rule.sum-compact» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ParacompactSpace (sp77) :=
  propLogic137 _ _ _ Shared01.fact428 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(T0Space (sp75)) :=
  propLogic47 _ _ Shared01.fact1029 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(T1Space (sp75)) :=
  propLogic1 _ _ fact2516 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp75)))

private theorem fact2518 : WeaklyLocallyCompactSpace Prop :=
  propLogic4 _ _ Shared01.fact1012 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X := (Prop)))

private theorem fact2519 : WeaklyLocallyCompactSpace (sp75) :=
  propLogic81 _ _ _ Shared01.fact1029 fact2518
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(RegularSpace (sp75)) :=
  propLogic84 _ _ _ Shared01.fact1029 Shared01.fact1017
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(T2Space (sp75)) :=
  propLogic39 _ _ _ fact2519 fact2520 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(T25Space (sp75)) :=
  propLogic1 _ _ fact2521 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  propLogic0 _ _ fact2522 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(CompletelyRegularSpace (sp75)) :=
  propLogic120 _ _ _ Shared01.fact1029 Shared01.fact1018
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : NormalSpace (sp75) :=
  propLogic81 _ _ _ Shared01.fact1029 Shared01.fact1021
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : CompletelyNormalSpace (sp75) :=
  propLogic61 _ _ _ Shared01.fact1029 Shared01.fact1015
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(PerfectlyNormalSpace (sp75)) :=
  propLogic84 _ _ _ Shared01.fact1029 Shared01.fact1033
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : PreconnectedSpace (sp75) :=
  propLogic61 _ _ _ Shared01.fact1029 Shared01.fact1020
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : TopologyByExample.PathPreconnectedSpace (sp75) :=
  propLogic81 _ _ _ Shared01.fact1029 Shared01.fact1019
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic120 _ _ _ Shared01.fact1029 Shared01.fact1011
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : LocallyConnectedSpace (sp75) :=
  propLogic81 _ _ _ Shared01.fact1029 Shared01.fact1024
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : LocallyPathConnectedSpace (sp75) :=
  propLogic81 _ _ _ Shared01.fact1029 Shared01.fact1023
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic47 _ _ Shared01.fact1029
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic24 _ _ Shared01.fact1029 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic1 _ _ fact2534 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  propLogic47 _ _ Shared01.fact1029
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  propLogic47 _ _ Shared01.fact1029
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic0 _ _ fact2537 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic1 _ _ fact2521 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(ZeroDimensionalSpace (sp75)) :=
  propLogic47 _ _ Shared01.fact1029 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic0 _ _ fact2516 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(DiscreteTopology (sp75)) :=
  propLogic0 _ _ fact2540 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic0 _ _ fact2520 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic0 _ _ fact2543 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic61 _ _ _ Shared01.fact1029 Shared01.fact1025
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : CompactSpace (sp75) :=
  propLogic61 _ _ _ Shared01.fact1029 Shared01.fact1012
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ParacompactSpace (sp75) :=
  propLogic81 _ _ _ Shared01.fact1029 Shared01.fact1032
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : T0Space (sp69) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1119 Shared01.fact1003
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(T1Space (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(T2Space (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(T25Space (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(RegularSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : ¬(CompletelyRegularSpace (sp69)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : NormalSpace (sp69) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1111 Shared01.fact1021
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : CompletelyNormalSpace (sp69) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1090 Shared01.fact1015
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : PreconnectedSpace (sp69) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1094 Shared01.fact1020
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1113 Shared01.fact1019
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : LocallyConnectedSpace (sp69) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1109 Shared01.fact1024
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : LocallyPathConnectedSpace (sp69) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1110 Shared01.fact1023
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1031
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic8 _ _ _ fact2559 fact2564 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic8 _ _ _ fact2561 fact2564 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1035
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1037
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1039
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic186 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1115
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(DiscreteTopology (sp69)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1026
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic191 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1013
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic192 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1014
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1098 Shared01.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : CompactSpace (sp69) :=
  propLogic185 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1085 Shared01.fact1012
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ParacompactSpace (sp69) :=
  propLogic184 _ _ _ _ _ Shared01.fact1107 Shared01.fact1029 Shared01.fact1112 Shared01.fact1032
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.SierpinskiCircle) :=
  propLogic8 _ _ _ Shared03.fact1099 fact780 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SierpinskiCircle) :=
  propLogic1 _ _ Shared03.fact1110 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1»
    (X := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(TotallyDisconnectedSpace TopologyByExample.SierpinskiCircle) :=
  propLogic1 _ _ Shared03.fact1110 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X
    := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : ¬(TotallySeparatedSpace TopologyByExample.SierpinskiCircle) :=
  propLogic1 _ _ fact1785 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(ZeroDimensionalSpace TopologyByExample.SierpinskiCircle) :=
  propLogic48 _ _ _ Shared03.fact1109 fact2581 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.SierpinskiCircle) :=
  propLogic11 _ _ _ Shared03.fact1099 fact780 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : ¬(DiscreteTopology TopologyByExample.SierpinskiCircle) :=
  propLogic0 _ _ Shared03.fact1105 (fun _ ↦
    «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.SierpinskiCircle) :=
  propLogic0 _ _ fact1785 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SierpinskiCircle) :=
  propLogic0 _ _ fact2585 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SierpinskiCircle)))

private theorem fact2587 : TopologyByExample.HasClosedPoint (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : T0Space (sp62) :=
  propLogic26 _ _ Shared03.fact1109 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : T0Space (sp19) :=
  propLogic184 _ _ _ _ _ fact2587 Shared01.fact114 fact2588 Shared01.fact103
    («conditional_rule.wedge-t0» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

private theorem condition2590 : Nonempty TopologyByExample.SierpinskiCircle := by
  have h5428 : Nonempty TopologyByExample.SierpinskiCircle :=
    TopologyByExample.SierpinskiCircle.nonempty
  exact h5428

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(T1Space (sp62)) :=
  have _h5429 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(T1Space (sp19)) :=
  propLogic186 _ _ _ _ _ fact2587 Shared01.fact114 fact2591 («conditional_rule.wedge-t1» (X :=
    (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(T2Space (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact90 («conditional_rule.wedge-t2» (X
    := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(T25Space (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic192 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(RegularSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic192 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(NormalSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact101
    («conditional_rule.wedge-normal» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic192 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : PreconnectedSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : PreconnectedSpace (sp19) :=
  propLogic185 _ _ _ _ _ fact2587 Shared01.fact114 fact2601 Shared01.fact107
    («conditional_rule.wedge-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : TopologyByExample.PathPreconnectedSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic184 _ _ _ _ _ fact2587 Shared01.fact114 fact2603 Shared01.fact120
    («conditional_rule.wedge-path-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : TopologyByExample.ArcConnectedSpace (sp62) :=
  have _h5458 : Nontrivial TopologyByExample.SierpinskiCircle := condition1660
  propLogic33 _ _ Shared03.fact1097 («conditional_rule.open-extension-arc-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : TopologyByExample.ArcConnectedSpace (sp19) :=
  propLogic185 _ _ _ _ _ fact2587 Shared01.fact114 fact2605 Shared01.fact87
    («conditional_rule.wedge-arc-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : LocallyConnectedSpace (sp62) :=
  propLogic26 _ _ Shared03.fact1107 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : LocallyConnectedSpace (sp19) :=
  propLogic184 _ _ _ _ _ fact2587 Shared01.fact114 fact2607 Shared01.fact117
    («conditional_rule.wedge-locally-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : LocallyPathConnectedSpace (sp62) :=
  propLogic26 _ _ Shared03.fact1106 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : LocallyPathConnectedSpace (sp19) :=
  propLogic184 _ _ _ _ _ fact2587 Shared01.fact114 fact2609 Shared01.fact118
    («conditional_rule.wedge-locally-path-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic63 _ _ _ Shared03.fact1105 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic186 _ _ _ _ _ fact2587 Shared01.fact114 fact2611
    («conditional_rule.wedge-locally-arc-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(DiscreteTopology (sp19)) :=
  propLogic192 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

private theorem fact2614 : ¬(Subsingleton (sp19)) :=
  propLogic1 _ _ fact2613 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic66 _ _ _ fact2606 fact2614 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact2615 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : TopologyByExample.StronglyConnectedSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : TopologyByExample.StronglyConnectedSpace (sp19) :=
  propLogic184 _ _ _ _ _ fact2587 Shared01.fact114 fact2617 Shared01.fact94
    («conditional_rule.wedge-strongly-connected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic191 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic192 _ _ _ _ _ fact2587 Shared01.fact114 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

private theorem fact2626 : TopologyByExample.CountablyParacompactSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic3 _ _ fact2626 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic185 _ _ _ _ _ fact2587 Shared01.fact114 fact2627 Shared01.fact110
    («conditional_rule.wedge-countably-metacompact» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : CompactSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : CompactSpace (sp19) :=
  propLogic185 _ _ _ _ _ fact2587 Shared01.fact114 fact2629 Shared01.fact89
    («conditional_rule.wedge-compact» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ParacompactSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ParacompactSpace (sp19) :=
  propLogic184 _ _ _ _ _ fact2587 Shared01.fact114 fact2631 Shared01.fact119
    («conditional_rule.wedge-paracompact» (X := (sp62)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(T2Space (sp62)) :=
  have _h5514 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(T25Space (sp62)) :=
  have _h5517 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  have _h5520 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(RegularSpace (sp62)) :=
  have _h5523 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : ¬(CompletelyRegularSpace (sp62)) :=
  have _h5526 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : NormalSpace (sp62) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : CompletelyNormalSpace (sp62) :=
  propLogic26 _ _ fact769 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(PerfectlyNormalSpace (sp62)) :=
  have _h5533 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic223 _ _ _ Shared03.fact1100 fact2578
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic62 _ _ fact2580 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  have _h5540 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(TotallyDisconnectedSpace (sp62)) :=
  have _h5543 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(TotallySeparatedSpace (sp62)) :=
  have _h5546 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(ZeroDimensionalSpace (sp62)) :=
  have _h5549 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic23 _ _ fact2583 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(DiscreteTopology (sp62)) :=
  have _h5554 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  have _h5557 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  have _h5560 : Nonempty TopologyByExample.SierpinskiCircle := condition2590
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : T0Space (sp60) :=
  propLogic26 _ _ Shared02.fact1115 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : ¬(T1Space (sp60)) :=
  have _h5565 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : ¬(T2Space (sp60)) :=
  have _h5568 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(T25Space (sp60)) :=
  have _h5571 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2655 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  have _h5574 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(RegularSpace (sp60)) :=
  have _h5577 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(CompletelyRegularSpace (sp60)) :=
  have _h5580 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : NormalSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : ¬(CompletelyNormalSpace (sp60)) :=
  propLogic23 _ _ Shared02.fact1100 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : ¬(PerfectlyNormalSpace (sp60)) :=
  have _h5587 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : PreconnectedSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : TopologyByExample.PathPreconnectedSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  have _h5594 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic24 _ _ Shared02.fact1121
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic23 _ _ Shared02.fact1126 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic23 _ _ Shared02.fact1122 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic63 _ _ _ Shared02.fact1123 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : TopologyByExample.HasDispersionPoint (sp60) :=
  propLogic64 _ _ Shared02.fact1130 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : TopologyByExample.BiconnectedSpace (sp60) :=
  propLogic3 _ _ fact2667 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : TopologyByExample.StronglyConnectedSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  have _h5609 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(TotallyDisconnectedSpace (sp60)) :=
  have _h5612 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TotallySeparatedSpace (sp60)) :=
  have _h5615 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : ¬(ZeroDimensionalSpace (sp60)) :=
  have _h5618 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic23 _ _ Shared02.fact1109 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ¬(DiscreteTopology (sp60)) :=
  have _h5623 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  have _h5626 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  have _h5629 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)))

private theorem fact2678 : TopologyByExample.CountablyParacompactSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic3 _ _ fact2678 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : CompactSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : ParacompactSpace (sp60) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : T1Space TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic3 _ _ fact2682 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : T0Space TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic3 _ _ fact2683 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : PerfectlyNormalSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : CompletelyNormalSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic3 _ _ fact2685 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : NormalSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2686 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2688 : R0Space TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2685 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : CompletelyRegularSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic5 _ _ _ fact2687 fact2688 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : CompactSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
    inferInstance

private theorem fact2691 : SigmaCompactSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2690 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2692 : LindelofSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic3 _ _ fact2691 (fun _ ↦ «conditional_rule.sigma-compact-implies-lindelof» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2693 : TopologyByExample.RealcompactSpace
    TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic117 _ _ _ _ fact2689 fact2684 fact2692 (fun _ _ _ ↦
    «conditional_rule.completely-regular-t0-lindelof-implies-realcompact» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : T2Space TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2693 (fun _ ↦ «conditional_rule.realcompact-implies-hausdorff» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic6 _ _ _ fact2689 fact2684 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : T25Space TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2695 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : RegularSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2689 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : PreconnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
    TopologyByExample.SplitIntervalPseudoArc.not_metrizableSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(DiscreteTopology TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic0 _ _ fact2699 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2701 : ¬(Subsingleton TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic1 _ _ fact2700 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic2 _ _ _ fact2682 fact2701 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic0 _ _ fact2702 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(LocallyConnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space)
    := TopologyByExample.SplitIntervalPseudoArc.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ¬(LocallyPathConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic1 _ _ fact2704 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic0 _ _ fact2705 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2707 : ¬(IndiscreteTopology TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic0 _ _ fact2705 (fun _ ↦ «conditional_rule.indiscrete-implies-locally-path-connected» (X
    := (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2708 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic10 _ _ _ fact2688 fact2707 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic11 _ _ _ fact2687 fact2708 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic181 _ _ _ _ fact2690 fact2687 fact2709 (fun _ _ _ ↦
    «conditional_rule.compact-normal-biconnected-implies-strongly-connected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic1 _ _ fact2710 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(TotallyDisconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic9 _ _ _ fact2698 fact2700 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : ¬(TotallySeparatedSpace TopologyByExample.SplitIntervalPseudoArc.Space)
    :=
  propLogic1 _ _ fact2712 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : ¬(ZeroDimensionalSpace TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic9 _ _ _ fact2698 fact2707 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic8 _ _ _ fact2683 fact2712 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) :=
  propLogic0 _ _ fact2699 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SplitIntervalPseudoArc.Space)))

private theorem fact2717 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic3 _ _ fact2685 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic3 _ _ fact2717 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : ParacompactSpace TopologyByExample.SplitIntervalPseudoArc.Space :=
  propLogic4 _ _ fact2690 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.SplitIntervalPseudoArc.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : T0Space ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1003 Shared01.fact1003 («conditional_rule.sum-t0» (X := (Prop)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(T1Space ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : ¬(T2Space ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : ¬(T25Space ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (Prop))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(RegularSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(CompletelyRegularSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (Prop)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : NormalSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1021 Shared01.fact1021 («conditional_rule.sum-normal» (X := (Prop))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : CompletelyNormalSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1015 Shared01.fact1015 («conditional_rule.sum-completely-normal» (X
    := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(PerfectlyNormalSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (Prop)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(PreconnectedSpace ((Prop) ⊕ (Prop))) :=
  have _h5724 : Nonempty Prop := condition2157
  have _h5725 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(TopologyByExample.PathPreconnectedSpace ((Prop) ⊕ (Prop))) :=
  have _h5728 : Nonempty Prop := condition2157
  have _h5729 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(TopologyByExample.ArcConnectedSpace ((Prop) ⊕ (Prop))) :=
  propLogic0 _ _ fact2731 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((Prop) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : LocallyConnectedSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1024 Shared01.fact1024 («conditional_rule.sum-locally-connected» (X
    := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : LocallyPathConnectedSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1023 Shared01.fact1023
    («conditional_rule.sum-locally-path-connected» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(TopologyByExample.LocallyArcConnectedSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1031 («conditional_rule.sum-locally-arc-connected» (X := (Prop)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologyByExample.BiconnectedSpace ((Prop) ⊕ (Prop))) :=
  propLogic0 _ _ fact2730 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := ((Prop) ⊕
    (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : ¬(TopologyByExample.HasDispersionPoint ((Prop) ⊕ (Prop))) :=
  propLogic8 _ _ _ fact2733 fact2731 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := ((Prop) ⊕
    (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : ¬(TopologyByExample.StronglyConnectedSpace ((Prop) ⊕ (Prop))) :=
  have _h5744 : Nonempty Prop := condition2157
  have _h5745 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1036 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ¬(TotallyDisconnectedSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1035 («conditional_rule.sum-totally-disconnected» (X := (Prop)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : ¬(TotallySeparatedSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1037 («conditional_rule.sum-totally-separated» (X := (Prop)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(ZeroDimensionalSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1039 («conditional_rule.sum-zero-dimensional» (X := (Prop)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : TopologyByExample.ScatteredSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1008 Shared01.fact1008 («conditional_rule.sum-scattered» (X :=
    (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(DiscreteTopology ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1026 («conditional_rule.sum-discrete» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(TopologicalSpace.MetrizableSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1013 («conditional_rule.sum-metrizable» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Prop) ⊕ (Prop))) :=
  propLogic179 _ _ Shared01.fact1014 («conditional_rule.sum-completely-metrizable» (X := (Prop)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : TopologyByExample.CountablyMetacompactSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1025 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : CompactSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1012 Shared01.fact1012 («conditional_rule.sum-compact» (X :=
    (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : ParacompactSpace ((Prop) ⊕ (Prop)) :=
  propLogic178 _ _ Shared01.fact1032 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (Prop)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : TopologyByExample.BiconnectedSpace Prop :=
  propLogic3 _ _ Shared01.fact1022 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (Prop)))
-- 000001000000000000000000000000: sum(mysior-space, indiscrete-loop-blowup(rudin-dowker-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness6 : (¬(T0Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧ (¬(T1Space
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(T2Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧ (¬(T25Space
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (RegularSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(NormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))))) := ⟨fact1, fact3, fact5, fact7, fact9, fact11,
    fact12, fact13, fact15, fact17, fact20, fact21, fact22, fact24, fact26, fact28, fact29, fact30,
    fact31, fact33, fact35, fact37, fact39, fact41, fact45, fact47, fact49, fact51, fact53, fact55⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises6 : Core.studyRow ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))) = (fun i ↦ (32
    : Nat).testBit i.val) :=
  Core.mk_realises 32 (dec_false fact1) (dec_false fact3) (dec_false fact5) (dec_false fact7)
    (dec_false fact9) (dec_true fact11) (dec_false fact12) (dec_false fact13) (dec_false fact15)
    (dec_false fact17) (dec_false fact20) (dec_false fact21) (dec_false fact22) (dec_false fact24)
    (dec_false fact26) (dec_false fact28) (dec_false fact29) (dec_false fact30) (dec_false fact31)
    (dec_false fact33) (dec_false fact35) (dec_false fact37) (dec_false fact39) (dec_false fact41)
    (dec_false fact45) (dec_false fact47) (dec_false fact49) (dec_false fact51) (dec_false fact53)
    (dec_false fact55)

/-- Existence of the indicated topological profile. -/
theorem existsRow6 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (32 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))), inferInstance, realises6⟩
-- 000001110000000000000000000000: indiscrete-loop-blowup(rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness13 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)))) := ⟨fact0, fact2, fact4, fact6, fact8, fact10, fact56,
    fact57, fact14, fact16, fact58, fact60, fact62, fact23, fact25, fact27, fact63, fact64, fact65,
    fact32, fact34, fact36, fact38, fact40, fact44, fact46, fact48, fact50, fact52, fact54⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises13 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (224 : Nat).testBit i.val) :=
  Core.mk_realises 224 (dec_false fact0) (dec_false fact2) (dec_false fact4) (dec_false fact6)
    (dec_false fact8) (dec_true fact10) (dec_true fact56) (dec_true fact57) (dec_false fact14)
    (dec_false fact16) (dec_false fact58) (dec_false fact60) (dec_false fact62) (dec_false fact23)
    (dec_false fact25) (dec_false fact27) (dec_false fact63) (dec_false fact64) (dec_false fact65)
    (dec_false fact32) (dec_false fact34) (dec_false fact36) (dec_false fact38) (dec_false fact40)
    (dec_false fact44) (dec_false fact46) (dec_false fact48) (dec_false fact50) (dec_false fact52)
    (dec_false fact54)

/-- Existence of the indicated topological profile. -/
theorem existsRow13 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (224 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises13⟩
-- 111111110000000000000000000000: sum(unit-interval, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness14 : (T0Space ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (T1Space
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (NormalSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallySeparatedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(DiscreteTopology ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.RudinDowker.Space)))) := ⟨fact66, fact67, fact68, fact69, fact70, fact71,
    fact72, fact73, fact74, fact75, fact78, fact79, fact80, fact81, fact82, fact83, fact84, fact86,
    fact87, fact85, fact88, fact89, fact90, fact91, fact92, fact93, fact94, fact95, fact96, fact97⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises14 : Core.studyRow ((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)) = (fun
    i ↦ (255 : Nat).testBit i.val) :=
  Core.mk_realises 255 (dec_true fact66) (dec_true fact67) (dec_true fact68) (dec_true fact69)
    (dec_true fact70) (dec_true fact71) (dec_true fact72) (dec_true fact73) (dec_false fact74)
    (dec_false fact75) (dec_false fact78) (dec_false fact79) (dec_false fact80) (dec_false fact81)
    (dec_false fact82) (dec_false fact83) (dec_false fact84) (dec_false fact86) (dec_false fact87)
    (dec_false fact85) (dec_false fact88) (dec_false fact89) (dec_false fact90) (dec_false fact91)
    (dec_false fact92) (dec_false fact93) (dec_false fact94) (dec_false fact95) (dec_false fact96)
    (dec_false fact97)

/-- Existence of the indicated topological profile. -/
theorem existsRow14 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (255 :
    Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance, realises14⟩
-- 111000000010000000000000000000: wedge(kirch-space, uniform-cone(rudin-dowker-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness22 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space)))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))))) := ⟨fact100, fact102,
    fact104, fact105, fact106, fact107, fact108, fact109, fact110, fact111, fact114, fact115,
    fact116, fact118, fact119, fact120, fact125, fact126, fact128, fact124, fact129, fact130,
    fact131, fact132, fact133, fact134, fact135, fact137, fact138, fact139⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises22 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.UniformCone
    (TopologyByExample.RudinDowker.Space))) = (fun i ↦ (1031 : Nat).testBit i.val) :=
  Core.mk_realises 1031 (dec_true fact100) (dec_true fact102) (dec_true fact104) (dec_false
    fact105) (dec_false fact106) (dec_false fact107) (dec_false fact108) (dec_false fact109)
    (dec_false fact110) (dec_false fact111) (dec_true fact114) (dec_false fact115) (dec_false
    fact116) (dec_false fact118) (dec_false fact119) (dec_false fact120) (dec_false fact125)
    (dec_false fact126) (dec_false fact128) (dec_false fact124) (dec_false fact129) (dec_false
    fact130) (dec_false fact131) (dec_false fact132) (dec_false fact133) (dec_false fact134)
    (dec_false fact135) (dec_false fact137) (dec_false fact138) (dec_false fact139)

/-- Existence of the indicated topological profile. -/
theorem existsRow22 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1031 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.UniformCone (TopologyByExample.RudinDowker.Space))), inferInstance,
    realises22⟩
-- 000000010010000000000000000000: product(indiscrete-pair, scattered-omega-one-nat-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness30 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (PreconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(LocallyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) := ⟨fact142, fact143, fact144, fact145,
    fact146, fact156, fact158, fact160, fact162, fact164, fact165, fact168, fact169, fact171,
    fact173, fact174, fact175, fact176, fact177, fact178, fact179, fact180, fact183, fact184,
    fact185, fact186, fact187, fact189, fact191, fact193⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises30 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)) = (fun i ↦ (1152 : Nat).testBit i.val) :=
  Core.mk_realises 1152 (dec_false fact142) (dec_false fact143) (dec_false fact144) (dec_false
    fact145) (dec_false fact146) (dec_false fact156) (dec_false fact158) (dec_true fact160)
    (dec_false fact162) (dec_false fact164) (dec_true fact165) (dec_false fact168) (dec_false
    fact169) (dec_false fact171) (dec_false fact173) (dec_false fact174) (dec_false fact175)
    (dec_false fact176) (dec_false fact177) (dec_false fact178) (dec_false fact179) (dec_false
    fact180) (dec_false fact183) (dec_false fact184) (dec_false fact185) (dec_false fact186)
    (dec_false fact187) (dec_false fact189) (dec_false fact191) (dec_false fact193)

/-- Existence of the indicated topological profile. -/
theorem existsRow30 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1152 :
    Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneNatTail)), inferInstance,
    realises30⟩
-- 000001110011000000000000000000: wedge(warsaw-circle, indiscrete-tail-blowup(rudin-arc-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness45 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) := ⟨fact195,
    fact196, fact197, fact198, fact199, fact200, fact201, fact202, fact203, fact204, fact205,
    fact206, fact207, fact208, fact209, fact210, fact211, fact214, fact215, fact216, fact217,
    fact218, fact219, fact220, fact221, fact222, fact223, fact224, fact225, fact226⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises45 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) = (fun i ↦ (3296 : Nat).testBit i.val) :=
  Core.mk_realises 3296 (dec_false fact195) (dec_false fact196) (dec_false fact197) (dec_false
    fact198) (dec_false fact199) (dec_true fact200) (dec_true fact201) (dec_true fact202)
    (dec_false fact203) (dec_false fact204) (dec_true fact205) (dec_true fact206) (dec_false
    fact207) (dec_false fact208) (dec_false fact209) (dec_false fact210) (dec_false fact211)
    (dec_false fact214) (dec_false fact215) (dec_false fact216) (dec_false fact217) (dec_false
    fact218) (dec_false fact219) (dec_false fact220) (dec_false fact221) (dec_false fact222)
    (dec_false fact223) (dec_false fact224) (dec_false fact225) (dec_false fact226)

/-- Existence of the indicated topological profile. -/
theorem existsRow45 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3296 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))), inferInstance,
    realises45⟩
-- 000001110011100000000000000000: wedge(warsaw-circle, indiscrete-loop-blowup(rudin-arc-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness62 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) := ⟨fact227,
    fact228, fact229, fact230, fact231, fact232, fact233, fact234, fact235, fact236, fact237,
    fact238, fact239, fact240, fact241, fact242, fact243, fact245, fact246, fact247, fact248,
    fact249, fact250, fact251, fact252, fact253, fact254, fact255, fact256, fact257⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises62 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) = (fun i ↦ (7392 : Nat).testBit i.val) :=
  Core.mk_realises 7392 (dec_false fact227) (dec_false fact228) (dec_false fact229) (dec_false
    fact230) (dec_false fact231) (dec_true fact232) (dec_true fact233) (dec_true fact234)
    (dec_false fact235) (dec_false fact236) (dec_true fact237) (dec_true fact238) (dec_true
    fact239) (dec_false fact240) (dec_false fact241) (dec_false fact242) (dec_false fact243)
    (dec_false fact245) (dec_false fact246) (dec_false fact247) (dec_false fact248) (dec_false
    fact249) (dec_false fact250) (dec_false fact251) (dec_false fact252) (dec_false fact253)
    (dec_false fact254) (dec_false fact255) (dec_false fact256) (dec_false fact257)

/-- Existence of the indicated topological profile. -/
theorem existsRow62 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7392 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))), inferInstance,
    realises62⟩
-- 111111110011100000000000000000: wedge(warsaw-circle, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness63 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)))) := ⟨fact258, fact259,
    fact260, fact261, fact262, fact263, fact264, fact265, fact266, fact267, fact268, fact269,
    fact270, fact271, fact272, fact273, fact275, fact276, fact277, fact278, fact279, fact280,
    fact281, fact282, fact283, fact284, fact285, fact286, fact287, fact288⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises63 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.RudinArcSpace)) = (fun i ↦ (7423 :
    Nat).testBit i.val) :=
  Core.mk_realises 7423 (dec_true fact258) (dec_true fact259) (dec_true fact260) (dec_true fact261)
    (dec_true fact262) (dec_true fact263) (dec_true fact264) (dec_true fact265) (dec_false fact266)
    (dec_false fact267) (dec_true fact268) (dec_true fact269) (dec_true fact270) (dec_false
    fact271) (dec_false fact272) (dec_false fact273) (dec_false fact275) (dec_false fact276)
    (dec_false fact277) (dec_false fact278) (dec_false fact279) (dec_false fact280) (dec_false
    fact281) (dec_false fact282) (dec_false fact283) (dec_false fact284) (dec_false fact285)
    (dec_false fact286) (dec_false fact287) (dec_false fact288)

/-- Existence of the indicated topological profile. -/
theorem existsRow63 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7423 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.RudinArcSpace)), inferInstance, realises63⟩
-- 000001110000010000000000000000: sum(indiscrete-pair, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness81 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace))))
    ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T25Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace))))
    ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace))))
    ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact289, fact290,
    fact291, fact292, fact293, fact294, fact295, fact296, fact297, fact298, fact300, fact301,
    fact302, fact303, fact304, fact305, fact306, fact307, fact308, fact309, fact310, fact311,
    fact312, fact313, fact314, fact315, fact316, fact317, fact318, fact319⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises81 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (8416 : Nat).testBit i.val) :=
  Core.mk_realises 8416 (dec_false fact289) (dec_false fact290) (dec_false fact291) (dec_false
    fact292) (dec_false fact293) (dec_true fact294) (dec_true fact295) (dec_true fact296)
    (dec_false fact297) (dec_false fact298) (dec_false fact300) (dec_false fact301) (dec_false
    fact302) (dec_true fact303) (dec_false fact304) (dec_false fact305) (dec_false fact306)
    (dec_false fact307) (dec_false fact308) (dec_false fact309) (dec_false fact310) (dec_false
    fact311) (dec_false fact312) (dec_false fact313) (dec_false fact314) (dec_false fact315)
    (dec_false fact316) (dec_false fact317) (dec_false fact318) (dec_false fact319)

/-- Existence of the indicated topological profile. -/
theorem existsRow81 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8416 :
    Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises81⟩
-- 111111110000010000000000000000: sum(long-circle, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness82 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (CompletelyRegularSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(PreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (LocallyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)))) := ⟨fact320,
    fact321, fact322, fact323, fact324, fact325, fact326, fact327, fact328, fact329, fact332,
    fact333, fact334, fact335, fact336, fact337, fact338, fact340, fact341, fact339, fact342,
    fact343, fact344, fact345, fact346, fact347, fact348, fact349, fact350, fact351⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises82 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RudinArcSpace)) = (fun i ↦ (8447 : Nat).testBit i.val) :=
  Core.mk_realises 8447 (dec_true fact320) (dec_true fact321) (dec_true fact322) (dec_true fact323)
    (dec_true fact324) (dec_true fact325) (dec_true fact326) (dec_true fact327) (dec_false fact328)
    (dec_false fact329) (dec_false fact332) (dec_false fact333) (dec_false fact334) (dec_true
    fact335) (dec_false fact336) (dec_false fact337) (dec_false fact338) (dec_false fact340)
    (dec_false fact341) (dec_false fact339) (dec_false fact342) (dec_false fact343) (dec_false
    fact344) (dec_false fact345) (dec_false fact346) (dec_false fact347) (dec_false fact348)
    (dec_false fact349) (dec_false fact350) (dec_false fact351)

/-- Existence of the indicated topological profile. -/
theorem existsRow82 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8447 :
    Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RudinArcSpace)), inferInstance,
    realises82⟩
-- 000001100010010000000000000000: indiscrete-loop-blowup(pathless-cone(rudin-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness96 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) := ⟨fact352, fact353, fact354, fact355, fact356,
    fact357, fact358, fact359, fact360, fact361, fact362, fact366, fact368, fact369, fact370,
    fact371, fact372, fact373, fact374, fact375, fact376, fact377, fact378, fact379, fact381,
    fact382, fact383, fact384, fact385, fact386⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises96 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))) = (fun i ↦ (9312 :
    Nat).testBit i.val) :=
  Core.mk_realises 9312 (dec_false fact352) (dec_false fact353) (dec_false fact354) (dec_false
    fact355) (dec_false fact356) (dec_true fact357) (dec_true fact358) (dec_false fact359)
    (dec_false fact360) (dec_false fact361) (dec_true fact362) (dec_false fact366) (dec_false
    fact368) (dec_true fact369) (dec_false fact370) (dec_false fact371) (dec_false fact372)
    (dec_false fact373) (dec_false fact374) (dec_false fact375) (dec_false fact376) (dec_false
    fact377) (dec_false fact378) (dec_false fact379) (dec_false fact381) (dec_false fact382)
    (dec_false fact383) (dec_false fact384) (dec_false fact385) (dec_false fact386)

/-- Existence of the indicated topological profile. -/
theorem existsRow96 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9312 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))), inferInstance, realises96⟩
-- 000000010010010000000000000000: wedge( poset-two-zeros, indiscrete-loop-blowup(
--   rudin-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness98 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))))) :=
    ⟨fact389, fact391, fact393, fact395, fact397, fact398, fact399, fact401, fact403, fact405,
    fact407, fact411, fact414, fact416, fact418, fact420, fact421, fact422, fact424, fact426,
    fact428, fact430, fact432, fact434, fact436, fact438, fact440, fact442, fact444, fact446⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises98 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))) = (fun i ↦ (9344 : Nat).testBit i.val) :=
  Core.mk_realises 9344 (dec_false fact389) (dec_false fact391) (dec_false fact393) (dec_false
    fact395) (dec_false fact397) (dec_false fact398) (dec_false fact399) (dec_true fact401)
    (dec_false fact403) (dec_false fact405) (dec_true fact407) (dec_false fact411) (dec_false
    fact414) (dec_true fact416) (dec_false fact418) (dec_false fact420) (dec_false fact421)
    (dec_false fact422) (dec_false fact424) (dec_false fact426) (dec_false fact428) (dec_false
    fact430) (dec_false fact432) (dec_false fact434) (dec_false fact436) (dec_false fact438)
    (dec_false fact440) (dec_false fact442) (dec_false fact444) (dec_false fact446)

/-- Existence of the indicated topological profile. -/
theorem existsRow98 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9344 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))),
    inferInstance, realises98⟩
-- 100000010010010000000000000000: wedge(poset-two-zeros, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness99 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact447, fact448, fact449, fact450, fact451,
    fact452, fact453, fact454, fact455, fact456, fact457, fact458, fact459, fact460, fact461,
    fact462, fact464, fact465, fact466, fact467, fact468, fact469, fact470, fact471, fact472,
    fact473, fact474, fact475, fact476, fact477⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises99 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (9345 :
    Nat).testBit i.val) :=
  Core.mk_realises 9345 (dec_true fact447) (dec_false fact448) (dec_false fact449) (dec_false
    fact450) (dec_false fact451) (dec_false fact452) (dec_false fact453) (dec_true fact454)
    (dec_false fact455) (dec_false fact456) (dec_true fact457) (dec_false fact458) (dec_false
    fact459) (dec_true fact460) (dec_false fact461) (dec_false fact462) (dec_false fact464)
    (dec_false fact465) (dec_false fact466) (dec_false fact467) (dec_false fact468) (dec_false
    fact469) (dec_false fact470) (dec_false fact471) (dec_false fact472) (dec_false fact473)
    (dec_false fact474) (dec_false fact475) (dec_false fact476) (dec_false fact477)

/-- Existence of the indicated topological profile. -/
theorem existsRow99 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9345 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises99⟩
-- 000001110010010000000000000000: indiscrete-loop-blowup(rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness100 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact388,
    fact390, fact392, fact394, fact396, fact478, fact479, fact400, fact402, fact404, fact406,
    fact410, fact413, fact415, fact417, fact419, fact480, fact481, fact423, fact425, fact427,
    fact429, fact431, fact433, fact435, fact437, fact439, fact441, fact443, fact445⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises100 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (9440 : Nat).testBit i.val) :=
  Core.mk_realises 9440 (dec_false fact388) (dec_false fact390) (dec_false fact392) (dec_false
    fact394) (dec_false fact396) (dec_true fact478) (dec_true fact479) (dec_true fact400)
    (dec_false fact402) (dec_false fact404) (dec_true fact406) (dec_false fact410) (dec_false
    fact413) (dec_true fact415) (dec_false fact417) (dec_false fact419) (dec_false fact480)
    (dec_false fact481) (dec_false fact423) (dec_false fact425) (dec_false fact427) (dec_false
    fact429) (dec_false fact431) (dec_false fact433) (dec_false fact435) (dec_false fact437)
    (dec_false fact439) (dec_false fact441) (dec_false fact443) (dec_false fact445)

/-- Existence of the indicated topological profile. -/
theorem existsRow100 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9440 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinBernsteinSpace)), inferInstance,
    realises100⟩
-- 111111110010010000000000000000: wedge(unit-interval, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness101 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact482, fact483, fact484, fact485, fact486,
    fact487, fact488, fact489, fact490, fact491, fact492, fact493, fact494, fact495, fact496,
    fact497, fact498, fact499, fact500, fact501, fact502, fact503, fact504, fact505, fact506,
    fact507, fact508, fact509, fact510, fact511⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises101 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (9471 : Nat).testBit i.val) :=
  Core.mk_realises 9471 (dec_true fact482) (dec_true fact483) (dec_true fact484) (dec_true fact485)
    (dec_true fact486) (dec_true fact487) (dec_true fact488) (dec_true fact489) (dec_false fact490)
    (dec_false fact491) (dec_true fact492) (dec_false fact493) (dec_false fact494) (dec_true
    fact495) (dec_false fact496) (dec_false fact497) (dec_false fact498) (dec_false fact499)
    (dec_false fact500) (dec_false fact501) (dec_false fact502) (dec_false fact503) (dec_false
    fact504) (dec_false fact505) (dec_false fact506) (dec_false fact507) (dec_false fact508)
    (dec_false fact509) (dec_false fact510) (dec_false fact511)

/-- Existence of the indicated topological profile. -/
theorem existsRow101 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9471 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.RudinBernsteinSpace)),
    inferInstance, realises101⟩
-- 000001100011010000000000000000: indiscrete-tail-blowup( uniform-cone( pathless-cone(
--   rudin-bernstein-space)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness110 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) := ⟨fact513,
    fact514, fact518, fact519, fact520, fact522, fact524, fact526, fact528, fact530, fact532,
    fact516, fact517, fact534, fact536, fact537, fact538, fact539, fact540, fact541, fact542,
    fact543, fact544, fact545, fact548, fact549, fact550, fact552, fact554, fact556⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises110 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) = (fun i ↦ (11360 : Nat).testBit i.val) :=
  Core.mk_realises 11360 (dec_false fact513) (dec_false fact514) (dec_false fact518) (dec_false
    fact519) (dec_false fact520) (dec_true fact522) (dec_true fact524) (dec_false fact526)
    (dec_false fact528) (dec_false fact530) (dec_true fact532) (dec_true fact516) (dec_false
    fact517) (dec_true fact534) (dec_false fact536) (dec_false fact537) (dec_false fact538)
    (dec_false fact539) (dec_false fact540) (dec_false fact541) (dec_false fact542) (dec_false
    fact543) (dec_false fact544) (dec_false fact545) (dec_false fact548) (dec_false fact549)
    (dec_false fact550) (dec_false fact552) (dec_false fact554) (dec_false fact556)

/-- Existence of the indicated topological profile. -/
theorem existsRow110 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11360
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))), inferInstance,
    realises110⟩
-- 000001110011010000000000000000: wedge(long-circle, indiscrete-tail-blowup(rudin-arc-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness113 : (¬(T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))))) := ⟨fact557, fact558, fact559, fact560, fact561, fact562,
    fact563, fact564, fact565, fact566, fact567, fact568, fact569, fact570, fact571, fact572,
    fact574, fact575, fact576, fact577, fact578, fact579, fact580, fact581, fact582, fact583,
    fact584, fact585, fact586, fact587⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises113 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) = (fun i ↦ (11488 : Nat).testBit i.val) :=
  Core.mk_realises 11488 (dec_false fact557) (dec_false fact558) (dec_false fact559) (dec_false
    fact560) (dec_false fact561) (dec_true fact562) (dec_true fact563) (dec_true fact564)
    (dec_false fact565) (dec_false fact566) (dec_true fact567) (dec_true fact568) (dec_false
    fact569) (dec_true fact570) (dec_false fact571) (dec_false fact572) (dec_false fact574)
    (dec_false fact575) (dec_false fact576) (dec_false fact577) (dec_false fact578) (dec_false
    fact579) (dec_false fact580) (dec_false fact581) (dec_false fact582) (dec_false fact583)
    (dec_false fact584) (dec_false fact585) (dec_false fact586) (dec_false fact587)

/-- Existence of the indicated topological profile. -/
theorem existsRow113 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11488
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))), inferInstance,
    realises113⟩
-- 000001100011110000000000000000: uniform-cone( indiscrete-loop-blowup( pathless-cone(
--   rudin-bernstein-space)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness126 : (¬(T0Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))))) := ⟨fact588,
    fact589, fact590, fact591, fact592, fact593, fact594, fact595, fact596, fact597, fact599,
    fact598, fact600, fact601, fact602, fact603, fact605, fact606, fact607, fact608, fact609,
    fact610, fact611, fact612, fact614, fact613, fact615, fact616, fact617, fact618⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises126 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) = (fun i ↦ (15456 : Nat).testBit i.val) :=
  Core.mk_realises 15456 (dec_false fact588) (dec_false fact589) (dec_false fact590) (dec_false
    fact591) (dec_false fact592) (dec_true fact593) (dec_true fact594) (dec_false fact595)
    (dec_false fact596) (dec_false fact597) (dec_true fact599) (dec_true fact598) (dec_true
    fact600) (dec_true fact601) (dec_false fact602) (dec_false fact603) (dec_false fact605)
    (dec_false fact606) (dec_false fact607) (dec_false fact608) (dec_false fact609) (dec_false
    fact610) (dec_false fact611) (dec_false fact612) (dec_false fact614) (dec_false fact613)
    (dec_false fact615) (dec_false fact616) (dec_false fact617) (dec_false fact618)

/-- Existence of the indicated topological profile. -/
theorem existsRow126 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15456
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))), inferInstance,
    realises126⟩
-- 111111100011110000000000000000: uniform-cone(pathless-cone(rudin-bernstein-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness127 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧ (T2Space
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))))) := ⟨fact619, fact620, fact621, fact622, fact623,
    fact521, fact523, fact525, fact527, fact529, fact531, fact515, fact624, fact533, fact535,
    fact625, fact629, fact630, fact632, fact636, fact637, fact638, fact639, fact640, fact634,
    fact633, fact641, fact551, fact553, fact555⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises127 : Core.studyRow (TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) = (fun i ↦ (15487 : Nat).testBit i.val) :=
  Core.mk_realises 15487 (dec_true fact619) (dec_true fact620) (dec_true fact621) (dec_true
    fact622) (dec_true fact623) (dec_true fact521) (dec_true fact523) (dec_false fact525)
    (dec_false fact527) (dec_false fact529) (dec_true fact531) (dec_true fact515) (dec_true
    fact624) (dec_true fact533) (dec_false fact535) (dec_false fact625) (dec_false fact629)
    (dec_false fact630) (dec_false fact632) (dec_false fact636) (dec_false fact637) (dec_false
    fact638) (dec_false fact639) (dec_false fact640) (dec_false fact634) (dec_false fact633)
    (dec_false fact641) (dec_false fact551) (dec_false fact553) (dec_false fact555)

/-- Existence of the indicated topological profile. -/
theorem existsRow127 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15487
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))), inferInstance, realises127⟩
-- 000001110011110000000000000000: wedge(long-circle, indiscrete-loop-blowup(rudin-arc-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness130 : (¬(T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) := ⟨fact642, fact643, fact644, fact645, fact646, fact647,
    fact648, fact649, fact650, fact651, fact652, fact653, fact654, fact655, fact656, fact657,
    fact658, fact659, fact660, fact661, fact662, fact663, fact664, fact665, fact666, fact667,
    fact668, fact669, fact670, fact671⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises130 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) = (fun i ↦ (15584 : Nat).testBit i.val) :=
  Core.mk_realises 15584 (dec_false fact642) (dec_false fact643) (dec_false fact644) (dec_false
    fact645) (dec_false fact646) (dec_true fact647) (dec_true fact648) (dec_true fact649)
    (dec_false fact650) (dec_false fact651) (dec_true fact652) (dec_true fact653) (dec_true
    fact654) (dec_true fact655) (dec_false fact656) (dec_false fact657) (dec_false fact658)
    (dec_false fact659) (dec_false fact660) (dec_false fact661) (dec_false fact662) (dec_false
    fact663) (dec_false fact664) (dec_false fact665) (dec_false fact666) (dec_false fact667)
    (dec_false fact668) (dec_false fact669) (dec_false fact670) (dec_false fact671)

/-- Existence of the indicated topological profile. -/
theorem existsRow130 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15584
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))), inferInstance,
    realises130⟩
-- 111111110011110000000000000000: wedge(long-circle, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness131 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)))) := ⟨fact672,
    fact673, fact674, fact675, fact676, fact677, fact678, fact679, fact680, fact681, fact682,
    fact683, fact684, fact685, fact686, fact687, fact688, fact689, fact690, fact691, fact692,
    fact693, fact694, fact695, fact696, fact697, fact698, fact699, fact700, fact701⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises131 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.RudinArcSpace)) = (fun i ↦ (15615 :
    Nat).testBit i.val) :=
  Core.mk_realises 15615 (dec_true fact672) (dec_true fact673) (dec_true fact674) (dec_true
    fact675) (dec_true fact676) (dec_true fact677) (dec_true fact678) (dec_true fact679) (dec_false
    fact680) (dec_false fact681) (dec_true fact682) (dec_true fact683) (dec_true fact684) (dec_true
    fact685) (dec_false fact686) (dec_false fact687) (dec_false fact688) (dec_false fact689)
    (dec_false fact690) (dec_false fact691) (dec_false fact692) (dec_false fact693) (dec_false
    fact694) (dec_false fact695) (dec_false fact696) (dec_false fact697) (dec_false fact698)
    (dec_false fact699) (dec_false fact700) (dec_false fact701)

/-- Existence of the indicated topological profile. -/
theorem existsRow131 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15615
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.RudinArcSpace)), inferInstance, realises131⟩
-- 000000010011011000000000000000: wedge(poset-two-zeros, indiscrete-loop-blowup(rudin-arc-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness152 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) := ⟨fact702,
    fact703, fact704, fact705, fact706, fact707, fact708, fact709, fact710, fact711, fact712,
    fact713, fact714, fact715, fact716, fact717, fact718, fact720, fact719, fact721, fact722,
    fact723, fact724, fact725, fact726, fact727, fact728, fact729, fact730, fact731⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises152 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) = (fun i ↦ (27776 : Nat).testBit i.val) :=
  Core.mk_realises 27776 (dec_false fact702) (dec_false fact703) (dec_false fact704) (dec_false
    fact705) (dec_false fact706) (dec_false fact707) (dec_false fact708) (dec_true fact709)
    (dec_false fact710) (dec_false fact711) (dec_true fact712) (dec_true fact713) (dec_false
    fact714) (dec_true fact715) (dec_true fact716) (dec_false fact717) (dec_false fact718)
    (dec_false fact720) (dec_false fact719) (dec_false fact721) (dec_false fact722) (dec_false
    fact723) (dec_false fact724) (dec_false fact725) (dec_false fact726) (dec_false fact727)
    (dec_false fact728) (dec_false fact729) (dec_false fact730) (dec_false fact731)

/-- Existence of the indicated topological profile. -/
theorem existsRow152 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27776
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))), inferInstance,
    realises152⟩
-- 100000010011011000000000000000: wedge(poset-two-zeros, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness153 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)))) := ⟨fact732, fact733,
    fact734, fact735, fact736, fact737, fact738, fact739, fact740, fact741, fact742, fact743,
    fact744, fact745, fact746, fact747, fact748, fact749, fact750, fact751, fact752, fact753,
    fact754, fact755, fact756, fact757, fact758, fact759, fact760, fact761⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises153 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.RudinArcSpace)) = (fun i ↦ (27777 :
    Nat).testBit i.val) :=
  Core.mk_realises 27777 (dec_true fact732) (dec_false fact733) (dec_false fact734) (dec_false
    fact735) (dec_false fact736) (dec_false fact737) (dec_false fact738) (dec_true fact739)
    (dec_false fact740) (dec_false fact741) (dec_true fact742) (dec_true fact743) (dec_false
    fact744) (dec_true fact745) (dec_true fact746) (dec_false fact747) (dec_false fact748)
    (dec_false fact749) (dec_false fact750) (dec_false fact751) (dec_false fact752) (dec_false
    fact753) (dec_false fact754) (dec_false fact755) (dec_false fact756) (dec_false fact757)
    (dec_false fact758) (dec_false fact759) (dec_false fact760) (dec_false fact761)

/-- Existence of the indicated topological profile. -/
theorem existsRow153 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27777
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.RudinArcSpace)), inferInstance, realises153⟩
-- 100000011011111000000000000000: wedge(sierpinski-circle, mixed-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness167 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)))) := ⟨fact762, fact763, fact764, fact765, fact766, fact767,
    fact768, fact771, fact772, fact773, fact774, fact775, fact776, fact777, fact778, fact779,
    fact783, fact784, fact785, fact786, fact787, fact788, fact789, fact790, fact791, fact792,
    fact793, fact794, fact795, fact796⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises167 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.MixedRay)) = (fun i ↦ (32129 :
    Nat).testBit i.val) :=
  Core.mk_realises 32129 (dec_true fact762) (dec_false fact763) (dec_false fact764) (dec_false
    fact765) (dec_false fact766) (dec_false fact767) (dec_false fact768) (dec_true fact771)
    (dec_true fact772) (dec_false fact773) (dec_true fact774) (dec_true fact775) (dec_true fact776)
    (dec_true fact777) (dec_true fact778) (dec_false fact779) (dec_false fact783) (dec_false
    fact784) (dec_false fact785) (dec_false fact786) (dec_false fact787) (dec_false fact788)
    (dec_false fact789) (dec_false fact790) (dec_false fact791) (dec_false fact792) (dec_false
    fact793) (dec_false fact794) (dec_false fact795) (dec_false fact796)

/-- Existence of the indicated topological profile. -/
theorem existsRow167 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (32129
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.MixedRay)), inferInstance, realises167⟩
-- 111000000000011100000000000000: sum(radial-plane, split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness172 : (T0Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T1Space
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (T2Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(T25Space
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact800, fact801, fact802, fact804,
    fact806, fact807, fact808, fact809, fact810, fact811, fact814, fact815, fact816, fact819,
    fact820, fact822, fact823, fact825, fact826, fact824, fact827, fact828, fact829, fact830,
    fact831, fact832, fact833, fact834, fact835, fact836⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises172 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)) = (fun i ↦ (57351 : Nat).testBit i.val)
    :=
  Core.mk_realises 57351 (dec_true fact800) (dec_true fact801) (dec_true fact802) (dec_false
    fact804) (dec_false fact806) (dec_false fact807) (dec_false fact808) (dec_false fact809)
    (dec_false fact810) (dec_false fact811) (dec_false fact814) (dec_false fact815) (dec_false
    fact816) (dec_true fact819) (dec_true fact820) (dec_true fact822) (dec_false fact823)
    (dec_false fact825) (dec_false fact826) (dec_false fact824) (dec_false fact827) (dec_false
    fact828) (dec_false fact829) (dec_false fact830) (dec_false fact831) (dec_false fact832)
    (dec_false fact833) (dec_false fact834) (dec_false fact835) (dec_false fact836)

/-- Existence of the indicated topological profile. -/
theorem existsRow172 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57351
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)),
    inferInstance, realises172⟩
-- 111111110000011100000000000000: sum(unit-interval, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness183 : (T0Space ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (T1Space
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (T2Space ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (LocallyConnectedSpace ((unitInterval)
    ⊕ (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.RudinArcSpace)))) := ⟨fact837, fact838, fact839, fact840, fact841, fact842,
    fact843, fact844, fact845, fact846, fact847, fact848, fact849, fact850, fact851, fact852,
    fact853, fact855, fact856, fact854, fact857, fact858, fact859, fact860, fact861, fact862,
    fact863, fact864, fact865, fact866⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises183 : Core.studyRow ((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)) = (fun i
    ↦ (57599 : Nat).testBit i.val) :=
  Core.mk_realises 57599 (dec_true fact837) (dec_true fact838) (dec_true fact839) (dec_true
    fact840) (dec_true fact841) (dec_true fact842) (dec_true fact843) (dec_true fact844) (dec_false
    fact845) (dec_false fact846) (dec_false fact847) (dec_false fact848) (dec_false fact849)
    (dec_true fact850) (dec_true fact851) (dec_true fact852) (dec_false fact853) (dec_false
    fact855) (dec_false fact856) (dec_false fact854) (dec_false fact857) (dec_false fact858)
    (dec_false fact859) (dec_false fact860) (dec_false fact861) (dec_false fact862) (dec_false
    fact863) (dec_false fact864) (dec_false fact865) (dec_false fact866)

/-- Existence of the indicated topological profile. -/
theorem existsRow183 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57599
    : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.RudinArcSpace)), inferInstance, realises183⟩
-- 111000000011111100000000000000: wedge(radial-plane, split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness194 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact868, fact869, fact870, fact871,
    fact872, fact873, fact874, fact875, fact876, fact877, fact880, fact882, fact884, fact885,
    fact886, fact887, fact889, fact890, fact891, fact892, fact893, fact894, fact895, fact896,
    fact897, fact898, fact899, fact900, fact901, fact902⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises194 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.SplitOriginHewittCorkscrew.Space)) = (fun i
    ↦ (64519 : Nat).testBit i.val) :=
  Core.mk_realises 64519 (dec_true fact868) (dec_true fact869) (dec_true fact870) (dec_false
    fact871) (dec_false fact872) (dec_false fact873) (dec_false fact874) (dec_false fact875)
    (dec_false fact876) (dec_false fact877) (dec_true fact880) (dec_true fact882) (dec_true
    fact884) (dec_true fact885) (dec_true fact886) (dec_true fact887) (dec_false fact889)
    (dec_false fact890) (dec_false fact891) (dec_false fact892) (dec_false fact893) (dec_false
    fact894) (dec_false fact895) (dec_false fact896) (dec_false fact897) (dec_false fact898)
    (dec_false fact899) (dec_false fact900) (dec_false fact901) (dec_false fact902)

/-- Existence of the indicated topological profile. -/
theorem existsRow194 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64519
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)), inferInstance, realises194⟩
-- 111000000011100000100000000000: wedge( wedge( hewitt-condensed-comb,
--   split-origin-hewitt-corkscrew), hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness231 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact905, fact907, fact909, fact911, fact912,
    fact915, fact916, fact917, fact918, fact919, fact921, fact923, fact925, fact927, fact929,
    fact931, fact935, fact936, fact938, fact939, fact940, fact941, fact942, fact943, fact944,
    fact945, fact946, fact947, fact948, fact949⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises231 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (269319 : Nat).testBit i.val) :=
  Core.mk_realises 269319 (dec_true fact905) (dec_true fact907) (dec_true fact909) (dec_false
    fact911) (dec_false fact912) (dec_false fact915) (dec_false fact916) (dec_false fact917)
    (dec_false fact918) (dec_false fact919) (dec_true fact921) (dec_true fact923) (dec_true
    fact925) (dec_false fact927) (dec_false fact929) (dec_false fact931) (dec_false fact935)
    (dec_false fact936) (dec_true fact938) (dec_false fact939) (dec_false fact940) (dec_false
    fact941) (dec_false fact942) (dec_false fact943) (dec_false fact944) (dec_false fact945)
    (dec_false fact946) (dec_false fact947) (dec_false fact948) (dec_false fact949)

/-- Existence of the indicated topological profile. -/
theorem existsRow231 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269319
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises231⟩
-- 111000000011110000100000000000: wedge( wedge( hewitt-condensed-rudin-arc,
--   k-modified-hewitt-corkscrew), wedge( hewitt-condensed-bernstein-cone,
--   split-origin-hewitt-corkscrew))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness257 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))))) := ⟨fact952, fact954, fact956,
    fact958, fact960, fact962, fact964, fact966, fact968, fact970, fact972, fact974, fact976,
    fact978, fact980, fact982, fact985, fact986, fact988, fact984, fact990, fact992, fact994,
    fact996, fact998, fact1000, fact1002, fact1003, fact1005, fact1007⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises257 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) = (fun i ↦ (277511 : Nat).testBit i.val)
    :=
  Core.mk_realises 277511 (dec_true fact952) (dec_true fact954) (dec_true fact956) (dec_false
    fact958) (dec_false fact960) (dec_false fact962) (dec_false fact964) (dec_false fact966)
    (dec_false fact968) (dec_false fact970) (dec_true fact972) (dec_true fact974) (dec_true
    fact976) (dec_true fact978) (dec_false fact980) (dec_false fact982) (dec_false fact985)
    (dec_false fact986) (dec_true fact988) (dec_false fact984) (dec_false fact990) (dec_false
    fact992) (dec_false fact994) (dec_false fact996) (dec_false fact998) (dec_false fact1000)
    (dec_false fact1002) (dec_false fact1003) (dec_false fact1005) (dec_false fact1007)

/-- Existence of the indicated topological profile. -/
theorem existsRow257 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277511
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.KModifiedHewittCorkscrew.Space))
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))), inferInstance, realises257⟩
-- 111000000011111100100000000000: wedge(hewitt-condensed-rudin-arc, split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness287 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact1008, fact1009, fact1010,
    fact1011, fact1012, fact1013, fact1014, fact1015, fact1016, fact1017, fact1018, fact1019,
    fact1020, fact1021, fact1022, fact1023, fact1024, fact1025, fact1026, fact1027, fact1028,
    fact1029, fact1030, fact1031, fact1032, fact1033, fact1034, fact1035, fact1036, fact1037⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises287 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)) = (fun i ↦ (326663 : Nat).testBit i.val)
    :=
  Core.mk_realises 326663 (dec_true fact1008) (dec_true fact1009) (dec_true fact1010) (dec_false
    fact1011) (dec_false fact1012) (dec_false fact1013) (dec_false fact1014) (dec_false fact1015)
    (dec_false fact1016) (dec_false fact1017) (dec_true fact1018) (dec_true fact1019) (dec_true
    fact1020) (dec_true fact1021) (dec_true fact1022) (dec_true fact1023) (dec_false fact1024)
    (dec_false fact1025) (dec_true fact1026) (dec_false fact1027) (dec_false fact1028) (dec_false
    fact1029) (dec_false fact1030) (dec_false fact1031) (dec_false fact1032) (dec_false fact1033)
    (dec_false fact1034) (dec_false fact1035) (dec_false fact1036) (dec_false fact1037)

/-- Existence of the indicated topological profile. -/
theorem existsRow287 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326663
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)), inferInstance, realises287⟩
-- 111000000000000000010000000000: sum(kirch-space, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness298 : (T0Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(T25Space ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.RudinDowker.Space)))) := ⟨fact1038, fact1039, fact1040, fact1041,
    fact1042, fact1043, fact1044, fact1045, fact1046, fact1047, fact1049, fact1050, fact1051,
    fact1052, fact1053, fact1054, fact1055, fact1056, fact1057, fact1058, fact1059, fact1060,
    fact1061, fact1062, fact1063, fact1064, fact1065, fact1066, fact1067, fact1068⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises298 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (524295 : Nat).testBit i.val) :=
  Core.mk_realises 524295 (dec_true fact1038) (dec_true fact1039) (dec_true fact1040) (dec_false
    fact1041) (dec_false fact1042) (dec_false fact1043) (dec_false fact1044) (dec_false fact1045)
    (dec_false fact1046) (dec_false fact1047) (dec_false fact1049) (dec_false fact1050) (dec_false
    fact1051) (dec_false fact1052) (dec_false fact1053) (dec_false fact1054) (dec_false fact1055)
    (dec_false fact1056) (dec_false fact1057) (dec_true fact1058) (dec_false fact1059) (dec_false
    fact1060) (dec_false fact1061) (dec_false fact1062) (dec_false fact1063) (dec_false fact1064)
    (dec_false fact1065) (dec_false fact1066) (dec_false fact1067) (dec_false fact1068)

/-- Existence of the indicated topological profile. -/
theorem existsRow298 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524295
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises298⟩
-- 111111000000000000010000000000: wedge(rudin-dowker-space, pathless-cone(mysior-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness302 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) := ⟨fact1069, fact1070, fact1071, fact1072, fact1073, fact1074,
    fact1075, fact1076, fact1077, fact1078, fact1079, fact1080, fact1081, fact1082, fact1083,
    fact1084, fact1085, fact1086, fact1087, fact1088, fact1089, fact1090, fact1091, fact1092,
    fact1093, fact1094, fact1095, fact1096, fact1097, fact1098⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises302 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinDowker.Space) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))) = (fun i ↦ (524351 : Nat).testBit i.val) :=
  Core.mk_realises 524351 (dec_true fact1069) (dec_true fact1070) (dec_true fact1071) (dec_true
    fact1072) (dec_true fact1073) (dec_true fact1074) (dec_false fact1075) (dec_false fact1076)
    (dec_false fact1077) (dec_false fact1078) (dec_false fact1079) (dec_false fact1080) (dec_false
    fact1081) (dec_false fact1082) (dec_false fact1083) (dec_false fact1084) (dec_false fact1085)
    (dec_false fact1086) (dec_false fact1087) (dec_true fact1088) (dec_false fact1089) (dec_false
    fact1090) (dec_false fact1091) (dec_false fact1092) (dec_false fact1093) (dec_false fact1094)
    (dec_false fact1095) (dec_false fact1096) (dec_false fact1097) (dec_false fact1098)

/-- Existence of the indicated topological profile. -/
theorem existsRow302 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (524351
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinDowker.Space)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))), inferInstance, realises302⟩
-- 111111100010000000010000000000: pathless-cone(rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness312 : (T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space))) ∧ (RegularSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space))) ∧
    (CompletelyRegularSpace (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))
    ∧ (¬(NormalSpace (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)))) := ⟨fact1099,
    fact1100, fact1101, fact1102, fact1103, fact1104, fact1105, fact1106, fact1107, fact1108,
    fact1109, fact1113, fact1114, fact1115, fact1116, fact1117, fact1111, fact1118, fact1123,
    fact1110, fact1126, fact1127, fact1129, fact1130, fact1125, fact1131, fact1132, fact1133,
    fact1134, fact1135⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises312 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (525439 : Nat).testBit i.val) :=
  Core.mk_realises 525439 (dec_true fact1099) (dec_true fact1100) (dec_true fact1101) (dec_true
    fact1102) (dec_true fact1103) (dec_true fact1104) (dec_true fact1105) (dec_false fact1106)
    (dec_false fact1107) (dec_false fact1108) (dec_true fact1109) (dec_false fact1113) (dec_false
    fact1114) (dec_false fact1115) (dec_false fact1116) (dec_false fact1117) (dec_false fact1111)
    (dec_false fact1118) (dec_false fact1123) (dec_true fact1110) (dec_false fact1126) (dec_false
    fact1127) (dec_false fact1129) (dec_false fact1130) (dec_false fact1125) (dec_false fact1131)
    (dec_false fact1132) (dec_false fact1133) (dec_false fact1134) (dec_false fact1135)

/-- Existence of the indicated topological profile. -/
theorem existsRow312 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (525439
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises312⟩
-- 110000000010010000010000000000: wedge(cofinite-naturals, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness324 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact1136, fact1137, fact1138, fact1139,
    fact1140, fact1141, fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1148,
    fact1149, fact1150, fact1151, fact1152, fact1153, fact1154, fact1155, fact1156, fact1157,
    fact1158, fact1159, fact1160, fact1161, fact1162, fact1163, fact1164, fact1165⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises324 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (533507 : Nat).testBit i.val) :=
  Core.mk_realises 533507 (dec_true fact1136) (dec_true fact1137) (dec_false fact1138) (dec_false
    fact1139) (dec_false fact1140) (dec_false fact1141) (dec_false fact1142) (dec_false fact1143)
    (dec_false fact1144) (dec_false fact1145) (dec_true fact1146) (dec_false fact1147) (dec_false
    fact1148) (dec_true fact1149) (dec_false fact1150) (dec_false fact1151) (dec_false fact1152)
    (dec_false fact1153) (dec_false fact1154) (dec_true fact1155) (dec_false fact1156) (dec_false
    fact1157) (dec_false fact1158) (dec_false fact1159) (dec_false fact1160) (dec_false fact1161)
    (dec_false fact1162) (dec_false fact1163) (dec_false fact1164) (dec_false fact1165)

/-- Existence of the indicated topological profile. -/
theorem existsRow324 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533507
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises324⟩
-- 111000000010010000010000000000: wedge(kirch-space, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness325 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact1166, fact1167, fact1168, fact1169,
    fact1170, fact1171, fact1172, fact1173, fact1174, fact1175, fact1176, fact1177, fact1178,
    fact1179, fact1180, fact1181, fact1182, fact1183, fact1184, fact1185, fact1186, fact1187,
    fact1188, fact1189, fact1190, fact1191, fact1192, fact1193, fact1194, fact1195⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises325 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (533511 :
    Nat).testBit i.val) :=
  Core.mk_realises 533511 (dec_true fact1166) (dec_true fact1167) (dec_true fact1168) (dec_false
    fact1169) (dec_false fact1170) (dec_false fact1171) (dec_false fact1172) (dec_false fact1173)
    (dec_false fact1174) (dec_false fact1175) (dec_true fact1176) (dec_false fact1177) (dec_false
    fact1178) (dec_true fact1179) (dec_false fact1180) (dec_false fact1181) (dec_false fact1182)
    (dec_false fact1183) (dec_false fact1184) (dec_true fact1185) (dec_false fact1186) (dec_false
    fact1187) (dec_false fact1188) (dec_false fact1189) (dec_false fact1190) (dec_false fact1191)
    (dec_false fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false fact1195)

/-- Existence of the indicated topological profile. -/
theorem existsRow325 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533511
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises325⟩
-- 111111100010010000010000000000: pathless-cone(rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness330 : (T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))) ∧ (RegularSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)))) :=
    ⟨Shared01.fact814, Shared01.fact815, Shared01.fact816, Shared01.fact820, Shared01.fact794,
    Shared01.fact811, Shared01.fact787, Shared01.fact803, Shared01.fact782, Shared01.fact779,
    Shared01.fact788, fact365, fact367, Shared01.fact801, Shared01.fact798, Shared01.fact799,
    fact363, fact1196, Shared01.fact812, Shared01.fact797, Shared01.fact817, Shared01.fact818,
    Shared01.fact821, Shared01.fact813, Shared01.fact791, Shared01.fact780, Shared01.fact781,
    Shared01.fact789, Shared01.fact776, Shared01.fact805⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises330 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.RudinBernsteinSpace)) = (fun i ↦ (533631 : Nat).testBit i.val) :=
  Core.mk_realises 533631 (dec_true Shared01.fact814) (dec_true Shared01.fact815) (dec_true
    Shared01.fact816) (dec_true Shared01.fact820) (dec_true Shared01.fact794) (dec_true
    Shared01.fact811) (dec_true Shared01.fact787) (dec_false Shared01.fact803) (dec_false
    Shared01.fact782) (dec_false Shared01.fact779) (dec_true Shared01.fact788) (dec_false fact365)
    (dec_false fact367) (dec_true Shared01.fact801) (dec_false Shared01.fact798) (dec_false
    Shared01.fact799) (dec_false fact363) (dec_false fact1196) (dec_false Shared01.fact812)
    (dec_true Shared01.fact797) (dec_false Shared01.fact817) (dec_false Shared01.fact818)
    (dec_false Shared01.fact821) (dec_false Shared01.fact813) (dec_false Shared01.fact791)
    (dec_false Shared01.fact780) (dec_false Shared01.fact781) (dec_false Shared01.fact789)
    (dec_false Shared01.fact776) (dec_false Shared01.fact805)

/-- Existence of the indicated topological profile. -/
theorem existsRow330 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533631
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.RudinBernsteinSpace)), inferInstance,
    realises330⟩
-- 111111110010010000010000000000: rudin-bernstein-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness331 : (T0Space TopologyByExample.RudinBernsteinSpace) ∧ (T1Space
    TopologyByExample.RudinBernsteinSpace) ∧ (T2Space TopologyByExample.RudinBernsteinSpace) ∧
    (T25Space TopologyByExample.RudinBernsteinSpace) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.RudinBernsteinSpace) ∧
    (RegularSpace TopologyByExample.RudinBernsteinSpace) ∧ (CompletelyRegularSpace
    TopologyByExample.RudinBernsteinSpace) ∧ (NormalSpace TopologyByExample.RudinBernsteinSpace) ∧
    (¬(CompletelyNormalSpace TopologyByExample.RudinBernsteinSpace)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (PreconnectedSpace
    TopologyByExample.RudinBernsteinSpace) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (LocallyConnectedSpace
    TopologyByExample.RudinBernsteinSpace) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RudinBernsteinSpace) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(CompactSpace
    TopologyByExample.RudinBernsteinSpace)) ∧ (¬(ParacompactSpace
    TopologyByExample.RudinBernsteinSpace)) := ⟨Shared02.fact1077, Shared02.fact1069,
    Shared02.fact1059, Shared02.fact1095, Shared02.fact1078, Shared02.fact1089, Shared02.fact1071,
    Shared02.fact1068, Shared02.fact1064, Shared02.fact1065, Shared02.fact1072, fact409, fact412,
    Shared02.fact1086, Shared02.fact1084, Shared02.fact1085, fact1197, fact1198, Shared02.fact1093,
    Shared02.fact1083, Shared02.fact1090, Shared02.fact1094, Shared02.fact1096, Shared02.fact1091,
    Shared02.fact1076, Shared02.fact1066, Shared02.fact1067, Shared02.fact1060, Shared02.fact1063,
    Shared02.fact1087⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises331 : Core.studyRow (TopologyByExample.RudinBernsteinSpace) = (fun i ↦ (533759 :
    Nat).testBit i.val) :=
  Core.mk_realises 533759 (dec_true Shared02.fact1077) (dec_true Shared02.fact1069) (dec_true
    Shared02.fact1059) (dec_true Shared02.fact1095) (dec_true Shared02.fact1078) (dec_true
    Shared02.fact1089) (dec_true Shared02.fact1071) (dec_true Shared02.fact1068) (dec_false
    Shared02.fact1064) (dec_false Shared02.fact1065) (dec_true Shared02.fact1072) (dec_false
    fact409) (dec_false fact412) (dec_true Shared02.fact1086) (dec_false Shared02.fact1084)
    (dec_false Shared02.fact1085) (dec_false fact1197) (dec_false fact1198) (dec_false
    Shared02.fact1093) (dec_true Shared02.fact1083) (dec_false Shared02.fact1090) (dec_false
    Shared02.fact1094) (dec_false Shared02.fact1096) (dec_false Shared02.fact1091) (dec_false
    Shared02.fact1076) (dec_false Shared02.fact1066) (dec_false Shared02.fact1067) (dec_false
    Shared02.fact1060) (dec_false Shared02.fact1063) (dec_false Shared02.fact1087)

/-- Existence of the indicated topological profile. -/
theorem existsRow331 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533759
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RudinBernsteinSpace), inferInstance, realises331⟩
-- 111100000000000000011000000000: sum(rudin-dowker-space, scott-arens-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness370 : (T0Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare))) ∧ (T1Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare))) ∧ (T2Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare))) ∧ (T25Space ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(RegularSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(NormalSpace ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) ∧
    (¬(CompactSpace ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)))) := ⟨fact1202,
    fact1203, fact1206, fact1207, fact1209, fact1215, fact1217, fact1223, fact1224, fact1225,
    fact1227, fact1228, fact1229, fact1230, fact1231, fact1232, fact1233, fact1234, fact1235,
    fact1237, fact1238, fact1239, fact1240, fact1241, fact1242, fact1243, fact1244, fact1245,
    fact1246, fact1247⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises370 : Core.studyRow ((TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ScottArensSquare)) = (fun i ↦ (1572879 : Nat).testBit i.val) :=
  Core.mk_realises 1572879 (dec_true fact1202) (dec_true fact1203) (dec_true fact1206) (dec_true
    fact1207) (dec_false fact1209) (dec_false fact1215) (dec_false fact1217) (dec_false fact1223)
    (dec_false fact1224) (dec_false fact1225) (dec_false fact1227) (dec_false fact1228) (dec_false
    fact1229) (dec_false fact1230) (dec_false fact1231) (dec_false fact1232) (dec_false fact1233)
    (dec_false fact1234) (dec_false fact1235) (dec_true fact1237) (dec_true fact1238) (dec_false
    fact1239) (dec_false fact1240) (dec_false fact1241) (dec_false fact1242) (dec_false fact1243)
    (dec_false fact1244) (dec_false fact1245) (dec_false fact1246) (dec_false fact1247)

/-- Existence of the indicated topological profile. -/
theorem existsRow370 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1572879 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RudinDowker.Space) ⊕ (TopologyByExample.ScottArensSquare)), inferInstance,
    realises370⟩
-- 111111000000000000011100000000: sum(mysior-space, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness378 : (T0Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T1Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T2Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (T25Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space))) ∧ (RegularSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(NormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))
    ∧ (TotallySeparatedSpace ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)))) := ⟨fact1248, fact1249, fact1250, fact1251, fact1252,
    fact1253, fact1254, fact1255, fact1256, fact1257, fact1258, fact1259, fact1260, fact1261,
    fact1262, fact1263, fact1264, fact1265, fact1266, fact1267, fact1268, fact1269, fact1270,
    fact1271, fact1272, fact1273, fact1274, fact1275, fact1276, fact1277⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises378 : Core.studyRow ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (3670079 : Nat).testBit i.val) :=
  Core.mk_realises 3670079 (dec_true fact1248) (dec_true fact1249) (dec_true fact1250) (dec_true
    fact1251) (dec_true fact1252) (dec_true fact1253) (dec_false fact1254) (dec_false fact1255)
    (dec_false fact1256) (dec_false fact1257) (dec_false fact1258) (dec_false fact1259) (dec_false
    fact1260) (dec_false fact1261) (dec_false fact1262) (dec_false fact1263) (dec_false fact1264)
    (dec_false fact1265) (dec_false fact1266) (dec_true fact1267) (dec_true fact1268) (dec_true
    fact1269) (dec_false fact1270) (dec_false fact1271) (dec_false fact1272) (dec_false fact1273)
    (dec_false fact1274) (dec_false fact1275) (dec_false fact1276) (dec_false fact1277)

/-- Existence of the indicated topological profile. -/
theorem existsRow378 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (3670079 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance, realises378⟩
-- 000001110000000000000010000000: sum(indiscrete-pair, rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness383 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space))))
    ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T25Space ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (ZeroDimensionalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)))) := ⟨fact1278, fact1279,
    fact1280, fact1281, fact1282, fact1283, fact1284, fact1285, fact1286, fact1287, fact1288,
    fact1289, fact1290, fact1291, fact1292, fact1293, fact1294, fact1295, fact1296, fact1297,
    fact1298, fact1299, fact1300, fact1301, fact1302, fact1303, fact1304, fact1305, fact1306,
    fact1307⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises383 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (4194528 : Nat).testBit i.val) :=
  Core.mk_realises 4194528 (dec_false fact1278) (dec_false fact1279) (dec_false fact1280)
    (dec_false fact1281) (dec_false fact1282) (dec_true fact1283) (dec_true fact1284) (dec_true
    fact1285) (dec_false fact1286) (dec_false fact1287) (dec_false fact1288) (dec_false fact1289)
    (dec_false fact1290) (dec_false fact1291) (dec_false fact1292) (dec_false fact1293) (dec_false
    fact1294) (dec_false fact1295) (dec_false fact1296) (dec_false fact1297) (dec_false fact1298)
    (dec_false fact1299) (dec_true fact1300) (dec_false fact1301) (dec_false fact1302) (dec_false
    fact1303) (dec_false fact1304) (dec_false fact1305) (dec_false fact1306) (dec_false fact1307)

/-- Existence of the indicated topological profile. -/
theorem existsRow383 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (4194528 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinDowker.Space)), inferInstance, realises383⟩
-- 111111110000000000011110000000: rudin-dowker-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness386 : (T0Space TopologyByExample.RudinDowker.Space) ∧ (T1Space
    TopologyByExample.RudinDowker.Space) ∧ (T2Space TopologyByExample.RudinDowker.Space) ∧
    (T25Space TopologyByExample.RudinDowker.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.RudinDowker.Space) ∧ (RegularSpace TopologyByExample.RudinDowker.Space) ∧
    (CompletelyRegularSpace TopologyByExample.RudinDowker.Space) ∧ (NormalSpace
    TopologyByExample.RudinDowker.Space) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(PreconnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RudinDowker.Space)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.RudinDowker.Space) ∧ (TotallyDisconnectedSpace
    TopologyByExample.RudinDowker.Space) ∧ (TotallySeparatedSpace
    TopologyByExample.RudinDowker.Space) ∧ (ZeroDimensionalSpace
    TopologyByExample.RudinDowker.Space) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RudinDowker.Space)) ∧ (¬(CompactSpace TopologyByExample.RudinDowker.Space)) ∧
    (¬(ParacompactSpace TopologyByExample.RudinDowker.Space)) := ⟨Shared02.fact1115,
    Shared02.fact1105, Shared02.fact1097, Shared02.fact1131, Shared02.fact1116, Shared02.fact1124,
    Shared02.fact1107, Shared02.fact1104, Shared02.fact1100, Shared02.fact1101, Shared02.fact1112,
    fact59, fact61, Shared02.fact1126, Shared02.fact1122, Shared02.fact1123, fact1308, fact1309,
    Shared02.fact1128, Shared02.fact1121, Shared02.fact1130, Shared02.fact1129, Shared02.fact1125,
    Shared02.fact1109, Shared02.fact1110, Shared02.fact1102, Shared02.fact1103, Shared02.fact1114,
    Shared02.fact1099, Shared02.fact1127⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises386 : Core.studyRow (TopologyByExample.RudinDowker.Space) = (fun i ↦ (7864575 :
    Nat).testBit i.val) :=
  Core.mk_realises 7864575 (dec_true Shared02.fact1115) (dec_true Shared02.fact1105) (dec_true
    Shared02.fact1097) (dec_true Shared02.fact1131) (dec_true Shared02.fact1116) (dec_true
    Shared02.fact1124) (dec_true Shared02.fact1107) (dec_true Shared02.fact1104) (dec_false
    Shared02.fact1100) (dec_false Shared02.fact1101) (dec_false Shared02.fact1112) (dec_false
    fact59) (dec_false fact61) (dec_false Shared02.fact1126) (dec_false Shared02.fact1122)
    (dec_false Shared02.fact1123) (dec_false fact1308) (dec_false fact1309) (dec_false
    Shared02.fact1128) (dec_true Shared02.fact1121) (dec_true Shared02.fact1130) (dec_true
    Shared02.fact1129) (dec_true Shared02.fact1125) (dec_false Shared02.fact1109) (dec_false
    Shared02.fact1110) (dec_false Shared02.fact1102) (dec_false Shared02.fact1103) (dec_false
    Shared02.fact1114) (dec_false Shared02.fact1099) (dec_false Shared02.fact1127)

/-- Existence of the indicated topological profile. -/
theorem existsRow386 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (7864575 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.RudinDowker.Space), inferInstance, realises386⟩
-- 100000010000000000000001000000: sum(scattered-omega-one-nat-tail, scattered-omega-one-nat-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness389 : (T0Space ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail))) ∧ (¬(T1Space
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(T2Space ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(T25Space
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ScatteredOmegaOneNatTail)
    ⊕ (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(RegularSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (NormalSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail)))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ScatteredOmegaOneNatTail)
    ⊕ (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (TopologyByExample.ScatteredSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(CompactSpace
    ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)))) := ⟨fact1310, fact1311, fact1313, fact1315,
    fact1317, fact1318, fact1319, fact1320, fact1321, fact1322, fact1323, fact1324, fact1325,
    fact1326, fact1327, fact1329, fact1330, fact1331, fact1332, fact1334, fact1335, fact1337,
    fact1338, fact1339, fact1341, fact1343, fact1345, fact1346, fact1347, fact1348⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises389 : Core.studyRow ((TopologyByExample.ScatteredOmegaOneNatTail) ⊕
    (TopologyByExample.ScatteredOmegaOneNatTail)) = (fun i ↦ (8388737 : Nat).testBit i.val) :=
  Core.mk_realises 8388737 (dec_true fact1310) (dec_false fact1311) (dec_false fact1313) (dec_false
    fact1315) (dec_false fact1317) (dec_false fact1318) (dec_false fact1319) (dec_true fact1320)
    (dec_false fact1321) (dec_false fact1322) (dec_false fact1323) (dec_false fact1324) (dec_false
    fact1325) (dec_false fact1326) (dec_false fact1327) (dec_false fact1329) (dec_false fact1330)
    (dec_false fact1331) (dec_false fact1332) (dec_false fact1334) (dec_false fact1335) (dec_false
    fact1337) (dec_false fact1338) (dec_true fact1339) (dec_false fact1341) (dec_false fact1343)
    (dec_false fact1345) (dec_false fact1346) (dec_false fact1347) (dec_false fact1348)

/-- Existence of the indicated topological profile. -/
theorem existsRow389 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8388737 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ScatteredOmegaOneNatTail) ⊕ (TopologyByExample.ScatteredOmegaOneNatTail)),
    inferInstance, realises389⟩
-- 100000000010000000000001000000: product(khalimsky-line, scattered-omega-one-nat-tail)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness391 : (T0Space ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine)
    × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(T25Space ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (PreconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)))) := ⟨fact1349, fact1351, fact1352, fact1353,
    fact1354, fact1355, fact1356, fact1357, fact1358, fact1359, fact1360, fact1361, fact1362,
    fact1363, fact1364, fact1365, fact1366, fact1367, fact1368, fact1369, fact1370, fact1371,
    fact1372, fact1373, fact1374, fact1375, fact1376, fact1377, fact1378, fact1379⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises391 : Core.studyRow ((TopologyByExample.KhalimskyLine) ×
    (TopologyByExample.ScatteredOmegaOneNatTail)) = (fun i ↦ (8389633 : Nat).testBit i.val) :=
  Core.mk_realises 8389633 (dec_true fact1349) (dec_false fact1351) (dec_false fact1352) (dec_false
    fact1353) (dec_false fact1354) (dec_false fact1355) (dec_false fact1356) (dec_false fact1357)
    (dec_false fact1358) (dec_false fact1359) (dec_true fact1360) (dec_false fact1361) (dec_false
    fact1362) (dec_false fact1363) (dec_false fact1364) (dec_false fact1365) (dec_false fact1366)
    (dec_false fact1367) (dec_false fact1368) (dec_false fact1369) (dec_false fact1370) (dec_false
    fact1371) (dec_false fact1372) (dec_true fact1373) (dec_false fact1374) (dec_false fact1375)
    (dec_false fact1376) (dec_false fact1377) (dec_false fact1378) (dec_false fact1379)

/-- Existence of the indicated topological profile. -/
theorem existsRow391 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8389633 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) × (TopologyByExample.ScatteredOmegaOneNatTail)),
    inferInstance, realises391⟩
-- 100000010010000000000001000000: scattered-omega-one-nat-tail

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness392 : (T0Space TopologyByExample.ScatteredOmegaOneNatTail) ∧ (¬(T1Space
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(T2Space
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(T25Space
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(RegularSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (NormalSpace
    TopologyByExample.ScatteredOmegaOneNatTail) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (PreconnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.ScatteredOmegaOneNatTail))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.ScatteredOmegaOneNatTail)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.ScatteredOmegaOneNatTail) ∧ (¬(DiscreteTopology
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(CompactSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) ∧ (¬(ParacompactSpace
    TopologyByExample.ScatteredOmegaOneNatTail)) := ⟨fact148, fact153, fact1312, fact1314,
    fact1316, fact155, fact157, fact159, fact161, fact163, fact149, fact167, fact1380, fact170,
    fact172, fact1328, fact150, fact1381, fact166, fact1333, fact152, fact1336, fact182, fact147,
    fact1340, fact1342, fact1344, fact188, fact190, fact192⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises392 : Core.studyRow (TopologyByExample.ScatteredOmegaOneNatTail) = (fun i ↦
    (8389761 : Nat).testBit i.val) :=
  Core.mk_realises 8389761 (dec_true fact148) (dec_false fact153) (dec_false fact1312) (dec_false
    fact1314) (dec_false fact1316) (dec_false fact155) (dec_false fact157) (dec_true fact159)
    (dec_false fact161) (dec_false fact163) (dec_true fact149) (dec_false fact167) (dec_false
    fact1380) (dec_false fact170) (dec_false fact172) (dec_false fact1328) (dec_false fact150)
    (dec_false fact1381) (dec_false fact166) (dec_false fact1333) (dec_false fact152) (dec_false
    fact1336) (dec_false fact182) (dec_true fact147) (dec_false fact1340) (dec_false fact1342)
    (dec_false fact1344) (dec_false fact188) (dec_false fact190) (dec_false fact192)

/-- Existence of the indicated topological profile. -/
theorem existsRow392 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (8389761 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ScatteredOmegaOneNatTail), inferInstance, realises392⟩
-- 110000000000000000011001000000: sum(two-limit-sequence, solomon-scattered)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14
