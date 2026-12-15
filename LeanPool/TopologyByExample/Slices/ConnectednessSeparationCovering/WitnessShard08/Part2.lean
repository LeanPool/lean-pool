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
import LeanPool.TopologyByExample.Operators.ClosedExtension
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
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedCorkscrewBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedPlankBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.KnasterNonUrysohnBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterOmegaOneDispersionSpaces
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterTychonoffPlankBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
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
public import LeanPool.TopologyByExample.Theorems.IndiscreteCardinality
import LeanPool.TopologyByExample.Theorems.IntervalGaps
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.OrdinalRayArcs
import LeanPool.TopologyByExample.Theorems.OriginsMetacompact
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
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard08.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

private theorem condition1113 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h2205 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h2205
  have h2204 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h2205
    exact (inferInstance))
  exact h2204

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(T0Space (sp74)) :=
  have _h2203 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2206 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(T1Space (sp74)) :=
  have _h2209 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2210 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(T2Space (sp74)) :=
  have _h2213 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2214 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(T25Space (sp74)) :=
  have _h2217 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2218 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  have _h2221 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2222 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : T0Space TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.instT0Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(T1Space TopologyByExample.LeftRay) :=
    TopologyByExample.LeftRay.not_t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(R0Space TopologyByExample.LeftRay) :=
  propLogic8 _ _ _ fact1119 fact1120 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(RegularSpace TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1121 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(RegularSpace (sp74)) :=
  have _h2229 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2230 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic100 _ _ _ fact1122 («conditional_rule.product-regular» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(CompletelyRegularSpace TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1122 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(CompletelyRegularSpace (sp74)) :=
  have _h2235 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2236 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic100 _ _ _ fact1124 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : CompletelyNormalSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.instCompletelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : NormalSpace TopologyByExample.LeftRay :=
  propLogic4 _ _ fact1126 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.LeftRay)))

private theorem fact1128 : SeqCompactSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.instSeqCompactSpace

private theorem fact1129 : CountablyCompactSpace TopologyByExample.LeftRay :=
  propLogic3 _ _ fact1128 (fun _ ↦
    «conditional_rule.sequentially-compact-implies-countably-compact» (X :=
    (TopologyByExample.LeftRay)))

private theorem fact1130 : TopologyByExample.CountablyParacompactSpace TopologyByExample.LeftRay :=
  propLogic4 _ _ fact1129 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : NormalSpace (sp74) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ fact1127 fact1130 Shared00.fact428 Shared02.fact1149
    Shared00.fact454 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : CompletelyNormalSpace (sp74) :=
  have _h2247 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic43 _ _ _ Shared02.fact875 fact1126
    («conditional_rule.product-indiscrete-completely-normal» (X := (TopologyByExample.LeftRay)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(PerfectlyNormalSpace TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1121 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(PerfectlyNormalSpace (sp74)) :=
  have _h2252 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic28 _ _ fact1133 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : TopologyByExample.PathPreconnectedSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.instPathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : PreconnectedSpace TopologyByExample.LeftRay :=
  propLogic3 _ _ fact1135 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : PreconnectedSpace (sp74) :=
  propLogic5 _ _ _ fact1136 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.LeftRay)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : TopologyByExample.PathPreconnectedSpace (sp74) :=
  propLogic5 _ _ _ fact1135 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.LeftRay)) (Y :=
    (WithTopology (ℝ) ⊤)))

private theorem fact1139 : PreirreducibleSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.preirreducibleSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : TopologyByExample.StronglyConnectedSpace TopologyByExample.LeftRay :=
  propLogic4 _ _ fact1139 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.LeftRay)))

private theorem fact1141 : TopologyByExample.UltraconnectedSpace TopologyByExample.LeftRay :=
  propLogic41 _ _ _ fact1127 fact1140 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : TopologyByExample.ArcConnectedSpace (sp74) :=
  propLogic130 _ _ _ _ fact1141 Shared02.fact871 Shared02.fact878
    («conditional_rule.product-ultraconnected-arc-connected» (X := (TopologyByExample.LeftRay)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : LocallyPathConnectedSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.instLocallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : LocallyConnectedSpace TopologyByExample.LeftRay :=
  propLogic3 _ _ fact1143 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : LocallyConnectedSpace (sp74) :=
  propLogic5 _ _ _ fact1144 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.LeftRay)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : LocallyPathConnectedSpace (sp74) :=
  propLogic5 _ _ _ fact1143 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (TopologyByExample.LeftRay)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : TopologyByExample.LocallyArcConnectedSpace (sp74) :=
  propLogic233 _ _ _ _ fact1143 Shared02.fact875 Shared00.fact427
    («conditional_rule.product-locally-path-connected-large-indiscrete» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.LeftRay) :=
    TopologyByExample.OrdinalRayArcs.left.1

private theorem fact1149 : ¬(Subsingleton TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1148 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic167 _ _ _ fact1149 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact1150 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : TopologyByExample.StronglyConnectedSpace (sp74) :=
  propLogic5 _ _ _ fact1140 Shared02.fact1139 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (TopologyByExample.LeftRay)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  have _h2283 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2284 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TotallyDisconnectedSpace (sp74)) :=
  have _h2287 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2288 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TotallySeparatedSpace (sp74)) :=
  have _h2291 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2292 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(T2Space TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1120 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TotallySeparatedSpace TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1156 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(ZeroDimensionalSpace TopologyByExample.LeftRay) :=
  propLogic48 _ _ _ fact1119 fact1157 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(ZeroDimensionalSpace (sp74)) :=
  have _h2301 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2302 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic100 _ _ _ fact1158 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  have _h2305 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2306 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.LeftRay)
    := TopologyByExample.OrdinalRayArcs.left.2

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(DiscreteTopology TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1161 (fun _ ↦ «conditional_rule.discrete-implies-locally-arc-connected» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(DiscreteTopology (sp74)) :=
  have _h2311 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic28 _ _ fact1162 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  have _h2314 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2315 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  have _h2318 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2319 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.LeftRay :=
  propLogic3 _ _ fact1130 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic172 _ _ _ _ _ fact1166 Shared00.fact428
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1168 : ¬(LindelofSpace TopologyByExample.LeftRay) :=
    TopologyByExample.LeftRay.not_lindelofSpace

private theorem fact1169 : ¬(SigmaCompactSpace TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1168 (fun _ ↦ «conditional_rule.sigma-compact-implies-lindelof» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(CompactSpace TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1169 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(CompactSpace (sp74)) :=
  have _h2330 : Nonempty TopologyByExample.LeftRay := condition1112
  have _h2331 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic100 _ _ _ fact1170 («conditional_rule.product-compact» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

private theorem fact1172 : TopologicalSpace.SeparableSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.instSeparableSpace

private theorem fact1173 : ¬(TopologyByExample.MetacompactSpace TopologyByExample.LeftRay) :=
  propLogic7 _ _ _ fact1172 fact1168 (fun _ _ ↦
    «conditional_rule.separable-metacompact-implies-lindelof» (X := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(ParacompactSpace TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1173 (fun _ ↦ «conditional_rule.paracompact-implies-metacompact» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(ParacompactSpace (sp74)) :=
  have _h2338 : Nonempty (WithTopology (ℝ) ⊤) := condition1113
  propLogic28 _ _ fact1174 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.LeftRay)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : T0Space (sp43) :=
  propLogic178 _ _ fact228 fact228 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : T1Space (sp43) :=
  propLogic178 _ _ fact225 fact225 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : T2Space (sp43) :=
  propLogic178 _ _ fact224 fact224 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(T25Space (sp43)) :=
  propLogic179 _ _ fact238 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic179 _ _ fact239 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(RegularSpace (sp43)) :=
  propLogic179 _ _ fact411 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic179 _ _ fact240 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(NormalSpace (sp43)) :=
  propLogic179 _ _ fact241 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic179 _ _ fact244 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic179 _ _ fact414 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(PreconnectedSpace (sp43)) :=
  have _h2361 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  have _h2362 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  have _h2365 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  have _h2366 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact1187 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(LocallyConnectedSpace (sp43)) :=
  propLogic179 _ _ fact278 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic179 _ _ fact419 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic179 _ _ fact421 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic0 _ _ fact1186 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1192 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  have _h2381 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  have _h2382 : Nonempty TopologyByExample.KnasterNonUrysohnBouquet := condition226
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : TopologyByExample.TotallyPathDisconnectedSpace (sp43) :=
  propLogic178 _ _ fact424 fact424 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic179 _ _ fact280 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic179 _ _ fact427 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic179 _ _ fact429 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic179 _ _ fact431 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(DiscreteTopology (sp43)) :=
  propLogic179 _ _ fact279 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic179 _ _ fact435 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic179 _ _ fact437 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic178 _ _ fact825 fact825 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(CompactSpace (sp43)) :=
  propLogic179 _ _ fact281 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(ParacompactSpace (sp43)) :=
  propLogic179 _ _ fact284 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterNonUrysohnBouquet)) (Y :=
    (TopologyByExample.KnasterNonUrysohnBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : T0Space (sp41) :=
  propLogic178 _ _ fact474 fact474 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : T1Space (sp41) :=
  propLogic178 _ _ fact471 fact471 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : T2Space (sp41) :=
  propLogic178 _ _ fact470 fact470 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : T25Space (sp41) :=
  propLogic178 _ _ fact480 fact480 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : TopologyByExample.FunctionallyHausdorffSpace (sp41) :=
  propLogic178 _ _ fact482 fact482 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : RegularSpace (sp41) :=
  propLogic178 _ _ fact479 fact479 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : CompletelyRegularSpace (sp41) :=
  propLogic178 _ _ fact478 fact478 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(NormalSpace (sp41)) :=
  propLogic179 _ _ fact486 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic179 _ _ fact488 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic179 _ _ fact490 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(PreconnectedSpace (sp41)) :=
  have _h2427 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  have _h2428 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h2431 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  have _h2432 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact1217 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(LocallyConnectedSpace (sp41)) :=
  propLogic179 _ _ fact508 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic179 _ _ fact507 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic179 _ _ fact511 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact1216 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact1222 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h2447 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  have _h2448 : Nonempty TopologyByExample.KnasterDeletedPlankBouquet := condition472
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : TopologyByExample.TotallyPathDisconnectedSpace (sp41) :=
  propLogic178 _ _ fact506 fact506 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic179 _ _ fact517 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic179 _ _ fact519 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic179 _ _ fact521 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic179 _ _ fact523 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(DiscreteTopology (sp41)) :=
  propLogic179 _ _ fact502 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic179 _ _ fact527 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic179 _ _ fact529 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic178 _ _ fact593 fact593 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(CompactSpace (sp41)) :=
  propLogic179 _ _ fact496 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(ParacompactSpace (sp41)) :=
  propLogic179 _ _ fact526 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterDeletedPlankBouquet)) (Y :=
    (TopologyByExample.KnasterDeletedPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : T0Space (sp35) :=
  propLogic178 _ _ fact892 fact892 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : T1Space (sp35) :=
  propLogic178 _ _ fact598 fact598 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : T2Space (sp35) :=
  propLogic178 _ _ fact597 fact597 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : T25Space (sp35) :=
  propLogic178 _ _ fact897 fact897 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : TopologyByExample.FunctionallyHausdorffSpace (sp35) :=
  propLogic178 _ _ fact896 fact896 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : RegularSpace (sp35) :=
  propLogic178 _ _ fact609 fact609 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : CompletelyRegularSpace (sp35) :=
  propLogic178 _ _ fact608 fact608 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : NormalSpace (sp35) :=
  propLogic178 _ _ fact606 fact606 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic179 _ _ fact613 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic179 _ _ fact615 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(PreconnectedSpace (sp35)) :=
  have _h2493 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  have _h2494 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  have _h2497 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  have _h2498 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact1247 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic179 _ _ fact626 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic179 _ _ fact628 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic179 _ _ fact1061 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic0 _ _ fact1246 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact1252 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  have _h2513 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  have _h2514 : Nonempty TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition599
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
  propLogic36 _ _ _ fact598 fact618 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : TopologyByExample.TotallyPathDisconnectedSpace (sp35) :=
  propLogic178 _ _ fact1255 fact1255 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic179 _ _ fact1067 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic179 _ _ fact1069 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic179 _ _ fact1072 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic179 _ _ fact1074 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(DiscreteTopology (sp35)) :=
  propLogic179 _ _ fact639 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic179 _ _ fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic179 _ _ fact913 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic178 _ _ fact646 fact646 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(CompactSpace (sp35)) :=
  propLogic179 _ _ fact649 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(ParacompactSpace (sp35)) :=
  propLogic179 _ _ fact648 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : T0Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact122 fact892
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : T1Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact110 fact598
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : T2Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact108 fact597
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : T25Space (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact133 fact897
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : TopologyByExample.FunctionallyHausdorffSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact120 fact896
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : RegularSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact129 fact609
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : CompletelyRegularSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact112 fact608
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : NormalSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact109 fact606
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact600 fact613
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact600 fact615
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : PreconnectedSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact113 fact619
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(LocallyConnectedSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact600 fact626
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

private theorem condition1283 : Nontrivial TopologyByExample.KnasterOmegaOneTychonoffBouquet := by
  have h2573 : Nontrivial TopologyByExample.KnasterOmegaOneTychonoffBouquet :=
    TopologyByExample.KnasterOmegaOneTychonoffBouquet.nontrivial
  exact h2573

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h2574 : Nontrivial TopologyByExample.KnasterOmegaOneTychonoffBouquet := condition1283
  propLogic69 _ _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact113 fact619 Shared02.fact124
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact1284 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : TopologyByExample.TotallyPathDisconnectedSpace (sp7) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact93 fact1255
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(DiscreteTopology (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact600 fact906 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact115 fact646
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(CompactSpace (sp7)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact600 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(ParacompactSpace (sp7)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact600 fact648 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KnasterOmegaOneTychonoffBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : T2Space TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
    TopologyByExample.KnasterOmegaOnePlusOneBouquet.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : T1Space TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic3 _ _ fact1298 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

private theorem condition1300 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := by
  have h2606 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
    TopologyByExample.KnasterOmegaOnePlusOneBouquet.nonempty
  exact h2606

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : TopologyByExample.HasClosedPoint
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  have _h2607 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  propLogic3 _ _ fact1299 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : T0Space TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic3 _ _ fact1299 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : T0Space (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact19 fact1302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : T1Space (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact18 fact1299
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : T2Space (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact17 fact1298
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : CompletelyNormalSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet
    := TopologyByExample.KnasterOmegaOnePlusOneBouquet.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : NormalSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic4 _ _ fact1306 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

private theorem fact1308 : R0Space TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic3 _ _ fact1299 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : CompletelyRegularSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic5 _ _ _ fact1307 fact1308 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic6 _ _ _ fact1309 fact1302 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : T25Space TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic4 _ _ fact1310 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : T25Space (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact33 fact1311
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : TopologyByExample.FunctionallyHausdorffSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact20 fact1310
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : RegularSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic4 _ _ fact1309 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : RegularSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact27 fact1314
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : CompletelyRegularSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact13 fact1309
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : NormalSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact11 fact1307
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : CompletelyNormalSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact10 fact1306
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(PerfectlyNormalSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet)
    := TopologyByExample.KnasterOmegaOnePlusOneBouquet.not_perfectlyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic125 _ _ _ _ _ Shared00.fact22 fact1301 fact1319
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
    TopologyByExample.KnasterOmegaOnePlusOneBouquet.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic3 _ _ fact1321 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : PreconnectedSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic4 _ _ fact1322 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : PreconnectedSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact14 fact1323
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact5
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact6
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

private theorem fact1327 : ¬(IndiscreteTopology TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic0 _ _ fact1319 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

private theorem fact1328 : ¬(Subsingleton TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic1 _ _ fact1327 (fun _ ↦ «conditional_rule.subsingleton-implies-indiscrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(LocallyConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic54 _ _ _ _ fact1322 fact1298 fact1328 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(LocallyConnectedSpace (sp11)) :=
  propLogic125 _ _ _ _ _ Shared00.fact22 fact1301 fact1329
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact24
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact26
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1333 : Nontrivial TopologyByExample.KnasterOmegaOnePlusOneBouquet := by
  have h2665 : Nontrivial TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
    TopologyByExample.KnasterOmegaOnePlusOneBouquet.nontrivial
  exact h2665

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h2666 : Nontrivial TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1333
  propLogic69 _ _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact14 fact1323 Shared00.fact25
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact1334 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact31
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic36 _ _ _ fact1299 fact1322 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : TopologyByExample.TotallyPathDisconnectedSpace (sp11) :=
  propLogic123 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact0 fact1337
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact28
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BingHBernsteinSpace)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact29
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(DiscreteTopology (sp11)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact3 («conditional_rule.wedge-discrete»
    (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact2
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact8
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ParacompactSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
    TopologyByExample.KnasterOmegaOnePlusOneBouquet.paracompactSpace

private theorem fact1347 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic3 _ _ fact1346 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet :=
  propLogic3 _ _ fact1347 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic121 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact16 fact1348
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.BingHBernsteinSpace))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(CompactSpace (sp11)) :=
  propLogic150 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact7 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(ParacompactSpace (sp11)) :=
  propLogic124 _ _ _ _ _ Shared00.fact22 fact1301 Shared00.fact1
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BingHBernsteinSpace)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterDeletedCorkscrewBouquet :=
    TopologyByExample.KnasterDeletedCorkscrewBouquet.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : T0Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact575 fact1302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : T1Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact574 fact1299
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : T2Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact573 fact1298
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : T25Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact591 fact1311
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : TopologyByExample.FunctionallyHausdorffSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact576 fact1310
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KnasterBingHBouquet))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : RegularSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact587 fact1314
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : CompletelyRegularSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact569 fact1309
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterBingHBouquet)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : NormalSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact567 fact1307
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : CompletelyNormalSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact566 fact1306
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterBingHBouquet)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared02.fact578 fact1301 fact1319
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : PreconnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact570 fact1323
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact586
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact562
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact583
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterBingHBouquet)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact582
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KnasterBingHBouquet))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact580
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterBingHBouquet))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : TopologyByExample.HasDispersionPoint (sp12) :=
  propLogic210 _ _ _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact574 fact1299 Shared02.fact556
    fact1321 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : TopologyByExample.BiconnectedSpace (sp12) :=
  propLogic3 _ _ fact1369 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact585
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterBingHBouquet)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : TopologyByExample.TotallyPathDisconnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact581 fact1337
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact588
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterBingHBouquet))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact590
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterBingHBouquet)) (Y
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact592
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact589
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(DiscreteTopology (sp12)) :=
  propLogic114 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact560
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact559
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact564
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterBingHBouquet))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact572 fact1348
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterBingHBouquet))
    (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(CompactSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact563
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(ParacompactSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared02.fact578 fact1301 Shared02.fact558
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterBingHBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : T0Space (sp71) :=
  propLogic138 _ _ _ Shared03.fact901 fact1119 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(T1Space (sp71)) :=
  propLogic100 _ _ _ Shared00.fact532 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(T2Space (sp71)) :=
  propLogic100 _ _ _ Shared00.fact524 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(T25Space (sp71)) :=
  propLogic100 _ _ _ Shared00.fact534 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact522 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(RegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact528 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact515 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(NormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact877 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact878 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact527 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

private theorem condition1393 : Nonempty TopologyByExample.KhalimskyOmegaOne := by
  have h2781 : Nonempty TopologyByExample.KhalimskyOmegaOne := inferInstance
  exact h2781

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(PreconnectedSpace (sp71)) :=
  have _h2782 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition1393
  have _h2783 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyOmegaOne))
    (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h2786 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition1393
  have _h2787 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact1395 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : LocallyConnectedSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact891 fact1144 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact888 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared03.fact889 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact1394 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

private theorem fact1401 : ¬(TopologyByExample.HasCountableDispersionSet
    TopologyByExample.LeftRay) := TopologyByExample.leftRay_not_hasCountableDispersionSet

private theorem fact1402 : ¬(TopologyByExample.HasCountableDispersionSet (sp71)) :=
  propLogic97 _ _ _ fact1401 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact1402 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h2804 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition1393
  have _h2805 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact530 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact531 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact533 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact519 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : TopologyByExample.ScatteredSpace TopologyByExample.LeftRay :=
    TopologyByExample.LeftRay.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : TopologyByExample.ScatteredSpace (sp71) :=
  propLogic138 _ _ _ Shared03.fact869 fact1409 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(DiscreteTopology (sp71)) :=
  propLogic100 _ _ _ Shared00.fact520 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact525 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact509 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic138 _ _ _ Shared00.fact518 fact1166 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(CompactSpace (sp71)) :=
  propLogic97 _ _ _ fact1170 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(ParacompactSpace (sp71)) :=
  propLogic97 _ _ _ fact1174 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : T0Space (sp73) :=
  propLogic138 _ _ _ Shared03.fact533 fact1119 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(T1Space (sp73)) :=
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(T2Space (sp73)) :=
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(T25Space (sp73)) :=
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(RegularSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(NormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact528 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(CompletelyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact532 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact547 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

private theorem condition1427 : Nonempty TopologyByExample.KhalimskyLine := by
  have h2850 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h2850

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(PreconnectedSpace (sp73)) :=
  have _h2851 : Nonempty TopologyByExample.KhalimskyLine := condition1427
  have _h2852 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h2855 : Nonempty TopologyByExample.KhalimskyLine := condition1427
  have _h2856 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KhalimskyLine))
    (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact1429 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : LocallyConnectedSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact545 fact1144 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : LocallyPathConnectedSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact544 fact1143 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact543 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact1428 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

private theorem fact1435 : ¬(TopologyByExample.HasCountableDispersionSet (sp73)) :=
  propLogic97 _ _ _ fact1401 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic1 _ _ fact1435 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h2873 : Nonempty TopologyByExample.KhalimskyLine := condition1427
  have _h2874 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : TopologyByExample.ScatteredSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact516 fact1409 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(DiscreteTopology (sp73)) :=
  propLogic100 _ _ _ Shared03.fact538 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic138 _ _ _ Shared03.fact537 fact1166 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(CompactSpace (sp73)) :=
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(ParacompactSpace (sp73)) :=
  propLogic97 _ _ _ fact1174 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : T0Space (sp77) :=
  propLogic138 _ _ _ Shared01.fact860 fact1119 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(T1Space (sp77)) :=
  propLogic97 _ _ _ fact1120 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(T2Space (sp77)) :=
  propLogic97 _ _ _ fact1156 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(T25Space TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1156 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(T25Space (sp77)) :=
  propLogic97 _ _ _ fact1452 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.LeftRay) :=
  propLogic12 _ _ _ fact1140 fact1149 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp77)) :=
  propLogic97 _ _ _ fact1454 («conditional_rule.sum-functionally-hausdorff» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(RegularSpace (sp77)) :=
  propLogic97 _ _ _ fact1122 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(CompletelyRegularSpace (sp77)) :=
  propLogic97 _ _ _ fact1124 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : NormalSpace (sp77) :=
  propLogic138 _ _ _ Shared00.fact283 fact1127 («conditional_rule.sum-normal» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : CompletelyNormalSpace (sp77) :=
  propLogic138 _ _ _ Shared00.fact274 fact1126 («conditional_rule.sum-completely-normal» (X :=
    (Bool)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(PerfectlyNormalSpace (sp77)) :=
  propLogic97 _ _ _ fact1133 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

private theorem condition1461 : Nonempty Bool := by
  have h2924 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h2924
  have h2923 : Nonempty Bool := (by
    let X := Bool
    let h_nontrivial := h2924
    exact (inferInstance))
  exact h2923

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(PreconnectedSpace (sp77)) :=
  have _h2925 : Nonempty Bool := condition1461
  have _h2926 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TopologyByExample.PathPreconnectedSpace (sp77)) :=
  have _h2929 : Nonempty Bool := condition1461
  have _h2930 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(TopologyByExample.ArcConnectedSpace (sp77)) :=
  propLogic0 _ _ fact1463 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : LocallyConnectedSpace (sp77) :=
  propLogic138 _ _ _ Shared00.fact281 fact1144 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : LocallyPathConnectedSpace (sp77) :=
  propLogic138 _ _ _ Shared00.fact282 fact1143 («conditional_rule.sum-locally-path-connected» (X :=
    (Bool)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp77)) :=
  propLogic97 _ _ _ fact1161 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologyByExample.BiconnectedSpace (sp77)) :=
  propLogic0 _ _ fact1462 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp77)))

private theorem fact1469 : ¬(TopologyByExample.HasCountableDispersionSet (sp77)) :=
  propLogic97 _ _ _ fact1401 («conditional_rule.sum-has-countable-dispersion-set» (X := (Bool)) (Y
    := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(TopologyByExample.HasDispersionPoint (sp77)) :=
  propLogic1 _ _ fact1469 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp77)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TopologyByExample.StronglyConnectedSpace (sp77)) :=
  have _h2947 : Nonempty Bool := condition1461
  have _h2948 : Nonempty TopologyByExample.LeftRay := condition1112
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1120 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp77)) :=
  propLogic97 _ _ _ fact1472 («conditional_rule.sum-totally-path-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(TotallyDisconnectedSpace TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1120 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(TotallyDisconnectedSpace (sp77)) :=
  propLogic97 _ _ _ fact1474 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(TotallySeparatedSpace (sp77)) :=
  propLogic97 _ _ _ fact1157 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(ZeroDimensionalSpace (sp77)) :=
  propLogic97 _ _ _ fact1158 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : TopologyByExample.ScatteredSpace (sp77) :=
  propLogic138 _ _ _ Shared01.fact859 fact1409 («conditional_rule.sum-scattered» (X := (Bool)) (Y
    := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(DiscreteTopology (sp77)) :=
  propLogic97 _ _ _ fact1162 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1156 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologicalSpace.MetrizableSpace (sp77)) :=
  propLogic97 _ _ _ fact1480 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1480 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp77)) :=
  propLogic97 _ _ _ fact1482 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : TopologyByExample.CountablyMetacompactSpace (sp77) :=
  propLogic138 _ _ _ Shared00.fact277 fact1166 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(CompactSpace (sp77)) :=
  propLogic97 _ _ _ fact1170 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(ParacompactSpace (sp77)) :=
  propLogic97 _ _ _ fact1174 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1401 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X :=
    (TopologyByExample.LeftRay)))

private theorem fact1488 : ¬(SecondCountableTopology TopologyByExample.LeftRay) :=
  propLogic1 _ _ fact1168 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X :=
    (TopologyByExample.LeftRay)))

private theorem fact1489 : ¬(Finite TopologyByExample.LeftRay) :=
  propLogic0 _ _ fact1488 (fun _ ↦ «conditional_rule.finite-implies-second-countable» (X :=
    (TopologyByExample.LeftRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.LeftRay) :=
  propLogic175 _ _ _ _ fact1120 fact1487 fact1489 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X :=
    (TopologyByExample.LeftRay)) (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : T0Space (sp59) :=
  propLogic5 _ _ _ Shared00.fact570 Shared01.fact755 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1492 : Nonempty TopologyByExample.KnasterKuratowskiFan := by
  have h2991 : Nonempty TopologyByExample.KnasterKuratowskiFan := inferInstance
  exact h2991

private theorem condition1493 : Nonempty TopologyByExample.OverlappingInterval := by
  have h2993 : Nonempty TopologyByExample.OverlappingInterval := inferInstance
  exact h2993

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(T1Space (sp59)) :=
  have _h2992 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h2994 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact764 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(T2Space (sp59)) :=
  have _h2997 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h2998 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact765 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(T25Space (sp59)) :=
  have _h3001 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3002 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact769 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  have _h3005 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3006 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact754 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(RegularSpace (sp59)) :=
  have _h3009 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3010 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact738 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(CompletelyRegularSpace (sp59)) :=
  have _h3013 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3014 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact745 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(NormalSpace (sp59)) :=
  have _h3017 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic28 _ _ Shared01.fact761 («conditional_rule.product-normal-second-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(CompletelyNormalSpace (sp59)) :=
  have _h3020 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic28 _ _ Shared01.fact744 («conditional_rule.product-completely-normal-second-factor» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(PerfectlyNormalSpace (sp59)) :=
  have _h3023 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic28 _ _ Shared01.fact763 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : PreconnectedSpace (sp59) :=
  propLogic5 _ _ _ Shared00.fact554 Shared01.fact747 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h3028 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3029 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact565 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1504 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(LocallyConnectedSpace (sp59)) :=
  have _h3034 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3035 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact537 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(LocallyPathConnectedSpace (sp59)) :=
  have _h3038 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3039 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact562 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1507 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic167 _ _ _ Shared00.fact539 Shared01.fact753
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1509 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h3048 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3049 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact569 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  have _h3052 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3053 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact767 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TotallyDisconnectedSpace (sp59)) :=
  have _h3056 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3057 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact571 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(TotallySeparatedSpace (sp59)) :=
  have _h3060 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3061 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact572 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h3064 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3065 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact575 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h3068 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3069 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact568 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(DiscreteTopology (sp59)) :=
  have _h3072 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic28 _ _ Shared00.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  have _h3075 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3076 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic97 _ _ _ Shared01.fact739 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  have _h3079 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3080 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact543 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic172 _ _ _ _ _ Shared00.fact556 Shared01.fact736
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(CompactSpace (sp59)) :=
  have _h3085 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3086 : Nonempty TopologyByExample.OverlappingInterval := condition1493
  propLogic100 _ _ _ Shared00.fact542 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ParacompactSpace (sp59) :=
  propLogic126 _ _ _ Shared00.fact547 Shared01.fact736
    («conditional_rule.product-paracompact-compact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact1523 : TopologyByExample.HasClosedPoint (sp65) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(T0Space (sp65)) :=
  propLogic47 _ _ Shared00.fact561 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(T0Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1524 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(T1Space (sp65)) :=
  propLogic1 _ _ fact1524 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(T1Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1526 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(T2Space (sp65)) :=
  propLogic1 _ _ fact1526 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(T2Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1528 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(T25Space (sp65)) :=
  propLogic1 _ _ fact1528 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(T25Space (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1530 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic0 _ _ fact1530 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact1523 fact1532
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(RegularSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : NormalSpace (sp65) :=
  propLogic45 _ _ _ Shared00.fact561 Shared00.fact549
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : NormalSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact544 fact1536
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic111 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic149 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : PreconnectedSpace (sp65) :=
  propLogic43 _ _ _ Shared00.fact561 Shared00.fact554
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : PreconnectedSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact530 fact1540
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  propLogic46 _ _ _ Shared00.fact561 Shared00.fact565
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologyByExample.PathPreconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1542
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic44 _ _ _ Shared00.fact561 Shared00.fact540
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact1523 fact1544 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic46 _ _ _ Shared00.fact561 Shared00.fact537
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1546
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic46 _ _ _ Shared00.fact561 Shared00.fact562
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1548
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic47 _ _ Shared00.fact561
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1550
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  propLogic196 _ _ _ fact1525 fact1538 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp3)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact1552 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  propLogic47 _ _ Shared00.fact561
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1554
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic47 _ _ Shared00.fact561
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1556
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1556 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1558
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic1 _ _ fact1558 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1560
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic47 _ _ Shared00.fact561 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1562
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic0 _ _ fact1524 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1564 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

private theorem fact1566 : ¬(WeaklyLocallyCompactSpace (sp65)) :=
  propLogic46 _ _ _ Shared00.fact561 Shared00.fact574
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(DiscreteTopology (sp65)) :=
  propLogic0 _ _ fact1566 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(DiscreteTopology (sp3)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact1523 fact1567 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic0 _ _ fact1528 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic112 _ _ _ _ _ Shared02.fact539 fact1523 fact1569 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic0 _ _ fact1569 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact1523 fact1571
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic43 _ _ _ Shared00.fact561 Shared00.fact556
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic109 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact533 fact1573
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(CompactSpace (sp65)) :=
  propLogic44 _ _ _ Shared00.fact561 Shared00.fact542
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(CompactSpace (sp3)) :=
  propLogic173 _ _ _ _ _ Shared02.fact539 fact1523 fact1575 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ParacompactSpace (sp65) :=
  propLogic45 _ _ _ Shared00.fact561 Shared00.fact547
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ParacompactSpace (sp3) :=
  propLogic113 _ _ _ _ _ Shared02.fact539 fact1523 Shared02.fact545 fact1577
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : T2Space TopologyByExample.KnasterTychonoffPlankBouquet :=
    TopologyByExample.KnasterTychonoffPlankBouquet.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : T1Space TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic3 _ _ fact1579 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1581 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := by
  have h3206 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := inferInstance
  exact h3206

private theorem fact1582 : TopologyByExample.HasClosedPoint
    TopologyByExample.KnasterTychonoffPlankBouquet :=
  have _h3207 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic3 _ _ fact1580 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : T0Space TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic3 _ _ fact1580 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : T0Space (sp26) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact538 fact1583
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(T1Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact548 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(T2Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact550 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(T25Space (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(RegularSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(CompletelyRegularSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : NormalSpace TopologyByExample.KnasterTychonoffPlankBouquet :=
    TopologyByExample.KnasterTychonoffPlankBouquet.normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : NormalSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact544 fact1591
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterTychonoffPlankBouquet :=
    TopologyByExample.KnasterTychonoffPlankBouquet.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic3 _ _ fact1595 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : PreconnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic4 _ _ fact1596 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : PreconnectedSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact530 fact1597
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic36 _ _ _ fact1580 fact1596 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(CompletelyNormalSpace TopologyByExample.KnasterTychonoffPlankBouquet)
    := TopologyByExample.KnasterTychonoffPlankBouquet.not_completelyNormalSpace

private theorem fact1601 : ¬(∃ o : LinearOrder TopologyByExample.KnasterTychonoffPlankBouquet,
    @OrderTopology TopologyByExample.KnasterTychonoffPlankBouquet _ o.toPreorder) := by
  have h3243 : (∃ o : LinearOrder TopologyByExample.KnasterTychonoffPlankBouquet, @OrderTopology
    TopologyByExample.KnasterTychonoffPlankBouquet _ o.toPreorder) → (CompletelyNormalSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) := by
    let X : Type _ := TopologyByExample.KnasterTychonoffPlankBouquet
    intro h1
    exact («conditional_rule.linearly-orderable-implies-completely-normal» (X := X) (h1 := h1) :
    CompletelyNormalSpace TopologyByExample.KnasterTychonoffPlankBouquet)
  have h3242 : ¬(∃ o : LinearOrder TopologyByExample.KnasterTychonoffPlankBouquet, @OrderTopology
    TopologyByExample.KnasterTychonoffPlankBouquet _ o.toPreorder) := propLogic1
    (CompletelyNormalSpace TopologyByExample.KnasterTychonoffPlankBouquet) (∃ o : LinearOrder
    TopologyByExample.KnasterTychonoffPlankBouquet, @OrderTopology
    TopologyByExample.KnasterTychonoffPlankBouquet _ o.toPreorder) fact1600 h3243
  exact h3242

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(DiscreteTopology TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic0 _ _ fact1601 (fun _ ↦ «conditional_rule.discrete-implies-linearly-orderable» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic7 _ _ _ fact1599 fact1602 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1604 : R0Space TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic3 _ _ fact1580 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(PerfectlyNormalSpace TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic1 _ _ fact1600 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1606 : ¬(IndiscreteTopology TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic0 _ _ fact1605 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1607 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic10 _ _ _ fact1604 fact1606 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic51 _ _ _ _ fact1595 fact1603 fact1607 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : ¬(TopologyByExample.PathPreconnectedSpace (sp26)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 fact1582 fact1608 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(LocallyConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem condition1614 : Nontrivial TopologyByExample.KnasterTychonoffPlankBouquet := by
  have h3265 : Nontrivial TopologyByExample.KnasterTychonoffPlankBouquet :=
    TopologyByExample.KnasterTychonoffPlankBouquet.nontrivial
  exact h3265

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  have _h3266 : Nontrivial TopologyByExample.KnasterTychonoffPlankBouquet := condition1614
  propLogic69 _ _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact530 fact1597 Shared02.fact540
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact1615 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic11 _ _ _ fact1591 fact1607 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 fact1582 fact1617
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(DiscreteTopology (sp26)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet :=
    TopologyByExample.KnasterTychonoffPlankBouquet.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact533 fact1627
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1629 : TopologyByExample.PunctiformSpace
    TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic42 _ _ _ fact1579 fact1596 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-punctiform» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic9 _ _ _ fact1597 fact1602 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(CompactSpace TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic8 _ _ _ fact1629 fact1630 (fun _ _ ↦
    «conditional_rule.compact-punctiform-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(CompactSpace (sp26)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 fact1582 fact1631 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ParacompactSpace TopologyByExample.KnasterTychonoffPlankBouquet :=
    TopologyByExample.CompactParacompactProfiles.knasterTychonoffPlankBouquet_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ParacompactSpace (sp26) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 fact1582 Shared02.fact545 fact1633
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(T0Space (sp53)) :=
  propLogic47 _ _ fact1582 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(T1Space (sp53)) :=
  propLogic1 _ _ fact1635 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(T2Space (sp53)) :=
  propLogic1 _ _ fact1636 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(T25Space (sp53)) :=
  propLogic1 _ _ fact1637 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic0 _ _ fact1638 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : CompletelyRegularSpace TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic5 _ _ _ fact1591 fact1604 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : RegularSpace TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic4 _ _ fact1640 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : RegularSpace (sp53) :=
  propLogic45 _ _ _ fact1582 fact1641 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : CompletelyRegularSpace (sp53) :=
  propLogic43 _ _ _ fact1582 fact1640 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : NormalSpace (sp53) :=
  propLogic45 _ _ _ fact1582 fact1591 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic44 _ _ _ fact1582 fact1600 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic46 _ _ _ fact1582 fact1605 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : PreconnectedSpace (sp53) :=
  propLogic43 _ _ _ fact1582 fact1597 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  propLogic46 _ _ _ fact1582 fact1608 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1649 : ¬(Subsingleton TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic1 _ _ fact1602 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic12 _ _ _ fact1596 fact1649 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic44 _ _ _ fact1582 fact1650 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(LocallyConnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet)
    :=
  propLogic88 _ _ _ _ _ fact1583 fact1591 fact1595 fact1600 (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic46 _ _ _ fact1582 fact1652 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic46 _ _ _ fact1582 fact1603
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic47 _ _ fact1582 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic24 _ _ fact1582 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact1656 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  propLogic47 _ _ fact1582 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic47 _ _ fact1582 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic0 _ _ fact1659 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic1 _ _ fact1660 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic47 _ _ fact1582 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic0 _ _ fact1635 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp53)))

private theorem fact1664 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic236 _ _ _ _ fact1579 fact1596 fact1649 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1665 : ¬(WeaklyLocallyCompactSpace (sp53)) :=
  propLogic46 _ _ _ fact1582 fact1664
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(DiscreteTopology (sp53)) :=
  propLogic0 _ _ fact1665 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic0 _ _ fact1646 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic0 _ _ fact1667 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic43 _ _ _ fact1582 fact1627
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(CompactSpace (sp53)) :=
  propLogic44 _ _ _ fact1582 fact1631 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ParacompactSpace (sp53) :=
  propLogic45 _ _ _ fact1582 fact1633 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : T0Space (sp56) :=
  propLogic49 _ _ _ Shared00.fact570 Shared03.fact941 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : T1Space (sp56) :=
  propLogic49 _ _ _ Shared00.fact551 Shared00.fact657 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : T2Space (sp56) :=
  propLogic49 _ _ _ Shared00.fact548 Shared01.fact890 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : T25Space (sp56) :=
  propLogic49 _ _ _ Shared00.fact573 Shared00.fact666 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : TopologyByExample.FunctionallyHausdorffSpace (sp56) :=
  propLogic49 _ _ _ Shared00.fact559 Shared00.fact636 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : RegularSpace (sp56) :=
  propLogic49 _ _ _ Shared00.fact566 Shared02.fact506 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : CompletelyRegularSpace (sp56) :=
  propLogic49 _ _ _ Shared00.fact553 Shared02.fact488 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ParacompactSpace (sp56) :=
  propLogic126 _ _ _ Shared00.fact547 Shared03.fact442
    («conditional_rule.product-paracompact-compact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : NormalSpace (sp56) :=
  propLogic5 _ _ _ fact1679 fact1674 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp56)))

private theorem fact1681 : FirstCountableTopology TopologyByExample.KnasterKuratowskiFan :=
  propLogic3 _ _ Shared00.fact567 (fun _ ↦
    «conditional_rule.second-countable-implies-first-countable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared03.fact464 Shared00.fact551 fact1681 Shared00.fact538
    («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(PerfectlyNormalSpace (sp56)) :=
  have _h3399 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  propLogic28 _ _ Shared03.fact464 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : PreconnectedSpace (sp56) :=
  propLogic49 _ _ _ Shared00.fact554 Shared03.fact437 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

private theorem condition1685 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := by
  have h3405 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h3405

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h3404 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3406 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact565 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact1686 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(LocallyConnectedSpace (sp56)) :=
  have _h3411 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3412 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact537 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(LocallyPathConnectedSpace (sp56)) :=
  have _h3415 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3416 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact562 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact1689 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic194 _ _ _ Shared00.fact539 Shared00.fact656
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact1691 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h3425 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3426 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact569 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  have _h3429 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3430 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic93 _ _ _ Shared00.fact663 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TotallyDisconnectedSpace (sp56)) :=
  have _h3433 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3434 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact571 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TotallySeparatedSpace (sp56)) :=
  have _h3437 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3438 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact572 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(ZeroDimensionalSpace (sp56)) :=
  have _h3441 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3442 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact575 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  have _h3445 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3446 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact568 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(DiscreteTopology (sp56)) :=
  have _h3449 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic28 _ _ Shared00.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  have _h3452 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3453 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic93 _ _ _ Shared00.fact645 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  have _h3456 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3457 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact543 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic215 _ _ _ _ _ Shared00.fact556 Shared03.fact442
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(CompactSpace (sp56)) :=
  have _h3462 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition1492
  have _h3463 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition1685
  propLogic68 _ _ _ Shared00.fact542 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(T0Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact842
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(T1Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact843
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(T2Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact844
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(T25Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact848
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact828
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(RegularSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact841
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact824
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : NormalSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact549 Shared00.fact837
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : CompletelyNormalSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact546 Shared00.fact823
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact840
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : PreconnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact554 Shared00.fact825
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(CompactSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact1721 : ¬(Finite (sp6)) :=
  propLogic1 _ _ fact1720 (fun _ ↦ «conditional_rule.finite-implies-compact» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic196 _ _ _ fact1704 fact1721 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp6)) (h2 := h2))

private theorem fact1723 : ¬(IndiscreteTopology (sp6)) :=
  propLogic0 _ _ fact1713 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic196 _ _ _ fact1704 fact1723 (fun _ h2 ↦
    «conditional_rule.dispersion-point-not-t0-implies-indiscrete» (X := (sp6)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact846
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(DiscreteTopology (sp6)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact836
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact556 Shared00.fact827
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ParacompactSpace (sp6) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 Shared00.fact829 Shared00.fact547 Shared00.fact838
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : T0Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1082 fact1302
    («conditional_rule.wedge-t0» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(T1Space (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1094 («conditional_rule.wedge-t1»
    (X := (Topology.WithUpper ℕ)) (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(T2Space (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1095 («conditional_rule.wedge-t2»
    (X := (Topology.WithUpper ℕ)) (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(T25Space (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1096
    («conditional_rule.wedge-urysohn» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1081
    («conditional_rule.wedge-functionally-hausdorff» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(RegularSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1068
    («conditional_rule.wedge-regular» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1069
    («conditional_rule.wedge-completely-regular» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : NormalSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1084 fact1307
    («conditional_rule.wedge-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : CompletelyNormalSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1066 fact1306
    («conditional_rule.wedge-completely-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1319
    («conditional_rule.wedge-perfectly-normal» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : PreconnectedSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1072 fact1323
    («conditional_rule.wedge-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic2 _ _ _ fact1337 fact1328 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1747
    («conditional_rule.wedge-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic12 _ _ _ fact1322 fact1328 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 fact1301 fact1749
    («conditional_rule.wedge-arc-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1329
    («conditional_rule.wedge-locally-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic0 _ _ fact1319 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(DiscreteTopology TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic0 _ _ fact1752 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic7 _ _ _ fact1337 fact1753 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1754
    («conditional_rule.wedge-locally-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic9 _ _ _ fact1322 fact1753 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1756
    («conditional_rule.wedge-locally-arc-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  have _h3574 : Nontrivial TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1333
  propLogic69 _ _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1072 fact1323 Shared03.fact1088
    («conditional_rule.wedge-not-biconnected-left» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact1758 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

private theorem fact1760 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic10 _ _ _ fact1308 fact1327 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic11 _ _ _ fact1307 fact1760 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1761
    («conditional_rule.wedge-strongly-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1093
    («conditional_rule.wedge-totally-path-disconnected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic9 _ _ _ fact1323 fact1753 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1764
    («conditional_rule.wedge-totally-disconnected» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(TotallySeparatedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic1 _ _ fact1764 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1766
    («conditional_rule.wedge-totally-separated» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(ZeroDimensionalSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet)
    :=
  propLogic9 _ _ _ fact1323 fact1327 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1768
    («conditional_rule.wedge-zero-dimensional» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic8 _ _ _ fact1299 fact1764 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1770 («conditional_rule.wedge-scattered» (X
    := (Topology.WithUpper ℕ)) (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(DiscreteTopology (sp32)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 fact1301 fact1753 («conditional_rule.wedge-discrete» (X
    := (Topology.WithUpper ℕ)) (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic125 _ _ _ _ _ Shared03.fact1083 fact1301 fact1752 («conditional_rule.wedge-metrizable»
    (X := (Topology.WithUpper ℕ)) (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic0 _ _ fact1752 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 fact1301 fact1774
    («conditional_rule.wedge-completely-metrizable» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1076 fact1348
    («conditional_rule.wedge-countably-metacompact» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(CompactSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic188 _ _ _ _ fact1298 fact1322 fact1328 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(CompactSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared03.fact1083 fact1301 fact1777 («conditional_rule.wedge-compact» (X
    := (Topology.WithUpper ℕ)) (Y := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ParacompactSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact1083 fact1301 Shared03.fact1090 fact1346
    («conditional_rule.wedge-paracompact» (X := (Topology.WithUpper ℕ)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(T0Space (sp52)) :=
  propLogic47 _ _ fact1301 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(T1Space (sp52)) :=
  propLogic1 _ _ fact1780 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(T2Space (sp52)) :=
  propLogic1 _ _ fact1781 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(T25Space (sp52)) :=
  propLogic1 _ _ fact1782 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic0 _ _ fact1783 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : RegularSpace (sp52) :=
  propLogic45 _ _ _ fact1301 fact1314 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : CompletelyRegularSpace (sp52) :=
  propLogic43 _ _ _ fact1301 fact1309 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : NormalSpace (sp52) :=
  propLogic45 _ _ _ fact1301 fact1307 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : CompletelyNormalSpace (sp52) :=
  propLogic43 _ _ _ fact1301 fact1306 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic46 _ _ _ fact1301 fact1319 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : PreconnectedSpace (sp52) :=
  propLogic43 _ _ _ fact1301 fact1323 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  propLogic46 _ _ _ fact1301 fact1747 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic44 _ _ _ fact1301 fact1749 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(LocallyConnectedSpace (sp52)) :=
  propLogic46 _ _ _ fact1301 fact1329 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic46 _ _ _ fact1301 fact1754
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic47 _ _ fact1301 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic24 _ _ fact1301 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1796 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  propLogic47 _ _ fact1301 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic47 _ _ fact1301 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic0 _ _ fact1799 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic1 _ _ fact1800 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic47 _ _ fact1301 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic0 _ _ fact1780 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp52)))

private theorem fact1804 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) :=
  propLogic236 _ _ _ _ fact1298 fact1322 fact1328 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

private theorem fact1805 : ¬(WeaklyLocallyCompactSpace (sp52)) :=
  propLogic46 _ _ _ fact1301 fact1804
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(DiscreteTopology (sp52)) :=
  propLogic0 _ _ fact1805 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic0 _ _ fact1789 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic0 _ _ fact1807 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic43 _ _ _ fact1301 fact1348
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(CompactSpace (sp52)) :=
  propLogic44 _ _ _ fact1301 fact1777 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ParacompactSpace (sp52) :=
  propLogic45 _ _ _ fact1301 fact1346 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : T0Space (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact570 Shared03.fact941
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : T1Space (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact551 Shared00.fact657
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : T2Space (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact548 Shared01.fact890
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint
    TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : T25Space (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact573 Shared00.fact666
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : TopologyByExample.FunctionallyHausdorffSpace (sp27) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact559 Shared00.fact636
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : RegularSpace (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact566 Shared02.fact506
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : CompletelyRegularSpace (sp27) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact553 Shared02.fact488
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : NormalSpace (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact549 Shared03.fact468
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : CompletelyNormalSpace (sp27) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact546 Shared03.fact429
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : PreconnectedSpace (sp27) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact554 Shared03.fact437
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic12 _ _ _ fact1813 fact1828 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic12 _ _ _ fact1813 fact1828 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(DiscreteTopology (sp27)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact556 Shared03.fact445
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(CompactSpace (sp27)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ParacompactSpace (sp27) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared03.fact408 Shared00.fact547 Shared02.fact504
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (OnePoint TopologyByExample.OpenLongRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : RegularSpace (sp65) :=
  propLogic45 _ _ _ Shared00.fact561 Shared00.fact566
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : CompletelyRegularSpace (sp65) :=
  propLogic43 _ _ _ Shared00.fact561 Shared00.fact553
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : CompletelyNormalSpace (sp65) :=
  propLogic43 _ _ _ Shared00.fact561 Shared00.fact546
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : PerfectlyNormalSpace (sp65) :=
  propLogic45 _ _ _ Shared00.fact561 Shared00.fact545
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic24 _ _ Shared00.fact561 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1846 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : T1Space (sp76) :=
  (by
    let I := Bool
    exact (TopologyByExample.LineWithOrigins.t1Space))

private theorem condition1849 : Nonempty (sp76) := by
  have h3758 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h3758
  have h3759 : Nonempty Bool := (by
    let I := Bool
    let h_nontrivial := h3758
    exact (inferInstance))
  let : Nonempty Bool := h3759
  have h3757 : Nonempty (sp76) := (by
    let I := Bool
    let h_nontrivial := h3758
    let h_nonempty := h3759
    exact (inferInstance))
  exact h3757

private theorem fact1850 : TopologyByExample.HasClosedPoint (sp76) :=
  have _h3760 : Nonempty (sp76) := condition1849
  propLogic3 _ _ fact1848 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : T0Space (sp76) :=
  propLogic3 _ _ fact1848 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : T0Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact1850 Shared01.fact727 fact1851
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : T1Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact1850 Shared03.fact371 fact1848
    («conditional_rule.wedge-t1» (X := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : TopologyByExample.PathPreconnectedSpace (sp76) :=
  (by
    let I := Bool
    exact (TopologyByExample.LineWithOrigins.pathPreconnectedSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(TopologyByExample.ArcConnectedSpace (sp76)) :=
  have h3771 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h3771
  (by
    let I := Bool
    let h_nontrivial := h3771
    exact (TopologyByExample.not_arcConnectedSpace_lineWithOrigins))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(T2Space (sp76)) :=
  propLogic10 _ _ _ fact1854 fact1855 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(T2Space (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1856 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(T25Space (sp76)) :=
  propLogic1 _ _ fact1856 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(T25Space (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1858 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp76)) :=
  propLogic0 _ _ fact1858 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1860
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

private theorem fact1862 : ¬(TopologyByExample.SemiregularSpace (sp76)) :=
  have h3785 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h3785
  (by
    let I := Bool
    let h_nontrivial := h3785
    exact (TopologyByExample.LineWithOrigins.not_semiregularSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(RegularSpace (sp76)) :=
  propLogic0 _ _ fact1862 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(RegularSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1863 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(CompletelyRegularSpace (sp76)) :=
  propLogic0 _ _ fact1863 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1865
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : PreconnectedSpace (sp76) :=
  propLogic3 _ _ fact1854 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : TopologyByExample.LocallyArcConnectedSpace (sp76) :=
  (by
    let I := Bool
    exact (TopologyByExample.locallyArcConnectedSpace_lineWithOrigins))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(NormalSpace (sp76)) :=
  propLogic52 _ _ _ _ fact1867 fact1868 fact1855 (fun _ _ _ ↦
    «conditional_rule.normal-connected-locally-arc-connected-implies-arc-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(NormalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1869 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(CompletelyNormalSpace (sp76)) :=
  propLogic0 _ _ fact1869 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1871
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(PerfectlyNormalSpace (sp76)) :=
  propLogic1 _ _ fact1871 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1873
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : PreconnectedSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 fact1850 Shared03.fact383 fact1867
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : TopologyByExample.PathPreconnectedSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact1850 Shared03.fact397 fact1854
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1855 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact1850 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact1850 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 fact1850 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

private theorem fact1881 : ¬(Subsingleton (sp76)) :=
  propLogic1 _ _ fact1855 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  propLogic48 _ _ _ fact1854 fact1881 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1882
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic12 _ _ _ fact1853 fact1883 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic12 _ _ _ fact1853 fact1883 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp31)))

private theorem fact1886 : ¬(TopologyByExample.PseudocompactSpace (sp76)) :=
  have h3832 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h3832
  have h3833 : Nonempty Bool := (by
    let I := Bool
    let h_nontrivial := h3832
    exact (inferInstance))
  let : Nonempty Bool := h3833
  (by
    let I := Bool
    let h_nontrivial := h3832
    let h_nonempty := h3833
    exact (TopologyByExample.LineWithOrigins.not_pseudocompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  propLogic1 _ _ fact1886 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1887
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic9 _ _ _ fact1867 fact1881 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1889
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic1 _ _ fact1856 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1891
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

private theorem fact1893 : LocallyCompactSpace (sp76) :=
  (by
    let I := Bool
    exact (TopologyByExample.LineWithOrigins.locallyCompactSpace))

private theorem fact1894 : ¬(PrespectralSpace (sp76)) :=
    TopologyByExample.DomainTheorySeedValues.lineTwoOrigins_not_prespectralSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(ZeroDimensionalSpace (sp76)) :=
  propLogic10 _ _ _ fact1893 fact1894 (fun _ _ ↦
    «conditional_rule.zero-dimensional-locally-compact-implies-compact-open-basis» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1895
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic11 _ _ _ fact1854 fact1887 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1897 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(DiscreteTopology (sp76)) :=
  propLogic0 _ _ fact1895 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(DiscreteTopology (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1899 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  propLogic0 _ _ fact1856 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 fact1850 fact1901 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic0 _ _ fact1901 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1903
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  (by
    let I := Bool
    exact (TopologyByExample.LineWithOrigins.countablyMetacompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 fact1850 Shared03.fact387 fact1905
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (sp76)))

private theorem fact1907 : ¬(CountablyCompactSpace (sp76)) :=
  propLogic0 _ _ fact1886 (fun _ ↦ «conditional_rule.countably-compact-implies-pseudocompact» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(CompactSpace (sp76)) :=
  propLogic0 _ _ fact1907 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(CompactSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 fact1850 fact1908 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ParacompactSpace (sp76) :=
  have h3876 : Finite Bool := inferInstance
  let : Finite Bool := h3876
  (by
    let I := Bool
    let h_finite := h3876
    exact (TopologyByExample.LineWithOrigins.paracompactSpace))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ParacompactSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 fact1850 Shared03.fact394 fact1910
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y := (sp76)))

private theorem fact1912 : TopologyByExample.HasClosedPoint (sp68) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(T0Space (sp21)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(T1Space (sp21)) :=
  propLogic1 _ _ fact1913 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : TopologyByExample.PathPreconnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic45 _ _ _ fact1912 fact1915 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic24 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(T2Space (sp21)) :=
  propLogic10 _ _ _ fact1916 fact1917 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(T25Space (sp21)) :=
  propLogic1 _ _ fact1918 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic0 _ _ fact1919 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : RegularSpace (sp68) :=
  propLogic4 _ _ fact1641 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : RegularSpace (sp21) :=
  propLogic45 _ _ _ fact1912 fact1921 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : CompletelyRegularSpace (sp68) :=
  propLogic105 _ _ fact1640 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : CompletelyRegularSpace (sp21) :=
  propLogic43 _ _ _ fact1912 fact1923 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic3 _ _ fact1633 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : NormalSpace (sp68) :=
  propLogic80 _ _ _ fact1591 fact1925 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : NormalSpace (sp21) :=
  propLogic45 _ _ _ fact1912 fact1926 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(CompletelyNormalSpace (sp68)) :=
  propLogic32 _ _ fact1600 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic44 _ _ _ fact1912 fact1928 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic13 _ _ fact1605 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic46 _ _ _ fact1912 fact1930 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : PreconnectedSpace (sp68) :=
  propLogic3 _ _ fact1915 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : PreconnectedSpace (sp21) :=
  propLogic43 _ _ _ fact1912 fact1932 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic32 _ _ fact1652 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact1912 fact1934 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic32 _ _ fact1603 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact1912 fact1936
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic24 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact1939 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic0 _ _ fact1942 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic1 _ _ fact1918 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic0 _ _ fact1913 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp21)))

private theorem fact1947 : ¬(WeaklyLocallyCompactSpace (sp68)) :=
  propLogic107 _ _ fact1631 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact1948 : ¬(WeaklyLocallyCompactSpace (sp21)) :=
  propLogic46 _ _ _ fact1912 fact1947
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(DiscreteTopology (sp21)) :=
  propLogic0 _ _ fact1948 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic0 _ _ fact1931 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic0 _ _ fact1950 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic105 _ _ fact1627 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic43 _ _ _ fact1912 fact1952
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(CompactSpace (sp68)) :=
  propLogic32 _ _ fact1631 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(CompactSpace (sp21)) :=
  propLogic44 _ _ _ fact1912 fact1954 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ParacompactSpace (sp68) :=
  propLogic14 _ _ fact1633 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ParacompactSpace (sp21) :=
  propLogic45 _ _ _ fact1912 fact1956 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(T0Space (sp20)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(T1Space (sp20)) :=
  propLogic1 _ _ fact1958 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(T2Space (sp20)) :=
  propLogic1 _ _ fact1959 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(T25Space (sp20)) :=
  propLogic1 _ _ fact1960 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic0 _ _ fact1961 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : RegularSpace (sp20) :=
  propLogic45 _ _ _ fact1912 fact1921 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : CompletelyRegularSpace (sp20) :=
  propLogic43 _ _ _ fact1912 fact1923 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : NormalSpace (sp20) :=
  propLogic45 _ _ _ fact1912 fact1926 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic44 _ _ _ fact1912 fact1928 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic46 _ _ _ fact1912 fact1930 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : PreconnectedSpace (sp20) :=
  propLogic43 _ _ _ fact1912 fact1932 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : TopologyByExample.PathPreconnectedSpace (sp20) :=
  propLogic45 _ _ _ fact1912 fact1915 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : TopologyByExample.ArcConnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : TopologyByExample.ArcConnectedSpace (sp20) :=
  propLogic43 _ _ _ fact1912 fact1970 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(LocallyConnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact1912 fact1934 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact1912 fact1936
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic24 _ _ fact1912 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact1975 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic0 _ _ fact1978 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic1 _ _ fact1979 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic47 _ _ fact1912 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic0 _ _ fact1958 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp20)))

private theorem fact1983 : ¬(WeaklyLocallyCompactSpace (sp20)) :=
  propLogic46 _ _ _ fact1912 fact1947
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(DiscreteTopology (sp20)) :=
  propLogic0 _ _ fact1983 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic0 _ _ fact1967 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic0 _ _ fact1985 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic43 _ _ _ fact1912 fact1952
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(CompactSpace (sp20)) :=
  propLogic44 _ _ _ fact1912 fact1954 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ParacompactSpace (sp20) :=
  propLogic45 _ _ _ fact1912 fact1956 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : T0Space (sp68) :=
  propLogic105 _ _ fact1583 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : T1Space (sp68) :=
  propLogic105 _ _ fact1580 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : T2Space (sp68) :=
  propLogic4 _ _ fact1579 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic6 _ _ _ fact1640 fact1583 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : T25Space TopologyByExample.KnasterTychonoffPlankBouquet :=
  propLogic4 _ _ fact1993 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : T25Space (sp68) :=
  propLogic105 _ _ fact1994 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : TopologyByExample.FunctionallyHausdorffSpace (sp68) :=
  propLogic105 _ _ fact1993 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact1936 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  have _h4051 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact1998 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h4056 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

private theorem fact2001 : ¬(Subsingleton (sp68)) :=
  propLogic1 _ _ fact1998 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  propLogic48 _ _ _ fact1915 fact2001 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic0 _ _ fact1605 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic32 _ _ fact2003 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(DiscreteTopology (sp68)) :=
  propLogic0 _ _ fact2004 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic9 _ _ _ fact1932 fact2005 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic1 _ _ fact2006 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(ZeroDimensionalSpace (sp68)) :=
  have _h4073 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  have _h4076 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic0 _ _ fact2003 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic32 _ _ fact2010 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : T0Space (sp24) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact941 fact1851
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : T1Space (sp24) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1850 Shared00.fact657 fact1848
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(T2Space (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1856 («conditional_rule.wedge-t2» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(T25Space (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1858 («conditional_rule.wedge-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1860
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(RegularSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1863 («conditional_rule.wedge-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1865
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(NormalSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1869 («conditional_rule.wedge-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1871
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1873
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : PreconnectedSpace (sp24) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact437 fact1867
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact455 fact1854
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1855 («conditional_rule.wedge-arc-connected»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : LocallyPathConnectedSpace (sp76) :=
  propLogic4 _ _ fact1868 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : LocallyConnectedSpace (sp76) :=
  propLogic3 _ _ fact2025 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : LocallyConnectedSpace (sp24) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact417 fact2026
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic8 _ _ _ fact1854 fact1887 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic1 _ _ fact2030 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp76)))

private theorem condition2032 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := by
  have h4123 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := inferInstance
  exact h4123

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h4124 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition2032
  propLogic69 _ _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact437 fact1867 fact2031
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact2033 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1887
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1882
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1889
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1891
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1895
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1897 («conditional_rule.wedge-scattered» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(DiscreteTopology (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1899 («conditional_rule.wedge-discrete» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1850 fact1901 («conditional_rule.wedge-metrizable» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1903
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1850 Shared03.fact445 fact1905
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(CompactSpace (sp24)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1850 fact1908 («conditional_rule.wedge-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : ParacompactSpace (sp24) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1850 Shared02.fact504 fact1910
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : T0Space (sp14) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact787 fact1851
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : T1Space (sp14) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact788 fact1848
    («conditional_rule.wedge-t1» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(T2Space (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1856 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(T25Space (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1858 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1860
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(RegularSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1863 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1865
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : ¬(NormalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1869 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1871
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1873
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : PreconnectedSpace (sp14) :=
  propLogic109 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact761 fact1867
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact774 fact1854
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OpcHewittStarDoubledCircle))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1855 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : LocallyConnectedSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact771 fact2026
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : LocallyPathConnectedSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact770 fact2025
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic149 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact769
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

private theorem condition2063 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := by
  have h4185 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle :=
    TopologyByExample.OpcHewittStarDoubledCircle.nontrivial
  exact h4185

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h4186 : Nontrivial TopologyByExample.OpcHewittStarDoubledCircle := condition2063
  propLogic110 _ _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact761 fact1867 fact2031
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact2064 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1887
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1882
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1889
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1891
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1895
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1897 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(DiscreteTopology (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1899 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared02.fact768 fact1850 fact1901 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1903
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic109 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact764 fact1905
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(CompactSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared02.fact768 fact1850 fact1908 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OpcHewittStarDoubledCircle)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ParacompactSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared02.fact768 fact1850 Shared02.fact773 fact1910
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OpcHewittStarDoubledCircle)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(T0Space (sp5)) :=
  propLogic74 _ _ _ _ _ fact1850 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(T1Space (sp5)) :=
  propLogic74 _ _ _ _ _ fact1850 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(T2Space (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1856 («conditional_rule.wedge-t2» (X :=
    (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(T25Space (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1858 («conditional_rule.wedge-urysohn» (X :=
    (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1860
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(RegularSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1863 («conditional_rule.wedge-regular» (X :=
    (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1865
    («conditional_rule.wedge-completely-regular» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(NormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1869 («conditional_rule.wedge-normal» (X :=
    (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1871
    («conditional_rule.wedge-completely-normal» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1873
    («conditional_rule.wedge-perfectly-normal» (X := (sp76)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : PreconnectedSpace (sp5) :=
  propLogic70 _ _ _ _ _ fact1850 Shared00.fact782 fact1867 Shared00.fact777
    («conditional_rule.wedge-connected» (X := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ fact1850 Shared00.fact782 fact1854 Shared00.fact799
    («conditional_rule.wedge-path-connected» (X := (sp76)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1855 («conditional_rule.wedge-arc-connected»
    (X := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : LocallyConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ fact1850 Shared00.fact782 fact2026 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : LocallyPathConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ fact1850 Shared00.fact782 fact2025 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : TopologyByExample.LocallyArcConnectedSpace (sp5) :=
  propLogic72 _ _ _ _ _ fact1850 Shared00.fact782 fact1868 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  propLogic196 _ _ _ fact2078 fact2086 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp5)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1887
    («conditional_rule.wedge-strongly-connected» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic8 _ _ _ fact2091 fact2095 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1882
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1889
    («conditional_rule.wedge-totally-disconnected» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1891
    («conditional_rule.wedge-totally-separated» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1895
    («conditional_rule.wedge-zero-dimensional» (X := (sp76)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1897 («conditional_rule.wedge-scattered» (X
    := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(DiscreteTopology (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1899 («conditional_rule.wedge-discrete» (X
    := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic73 _ _ _ _ _ fact1850 Shared00.fact782 fact1901 («conditional_rule.wedge-metrizable» (X
    := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1903
    («conditional_rule.wedge-completely-metrizable» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic70 _ _ _ _ _ fact1850 Shared00.fact782 fact1905 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (sp76)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(CompactSpace (sp5)) :=
  propLogic114 _ _ _ _ _ fact1850 Shared00.fact782 fact1908 («conditional_rule.wedge-compact» (X :=
    (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ParacompactSpace (sp5) :=
  propLogic72 _ _ _ _ _ fact1850 Shared00.fact782 fact1910 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (sp76)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : T0Space (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact755 fact1851
    («conditional_rule.wedge-t0» (X := (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ¬(T1Space (sp28)) :=
  propLogic149 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(T2Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1856 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(T25Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1858 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1860
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(RegularSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1863 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1865
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(NormalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1869 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1871
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1873
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : PreconnectedSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact747 fact1867
    («conditional_rule.wedge-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact746 fact1854
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1855 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : LocallyConnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact759 fact2026
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : LocallyPathConnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact760 fact2025
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : TopologyByExample.LocallyArcConnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact730 fact1868
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1887
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic8 _ _ _ fact2119 fact2124 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic8 _ _ _ fact2121 fact2124 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1882
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1889
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1891
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.OverlappingInterval)) (Y
    := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1895
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1897 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(DiscreteTopology (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1899 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact757 fact1850 fact1901 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1903
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact750 fact1905
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.OverlappingInterval))
    (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(CompactSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact757 fact1850 fact1908 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.OverlappingInterval)) (Y := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ParacompactSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact757 fact1850 Shared01.fact762 fact1910
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.OverlappingInterval)) (Y :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : T0Space (sp46) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1003 fact1583
    («conditional_rule.wedge-t0» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(T1Space (sp46)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1004 («conditional_rule.wedge-t1»
    (X := (Prop)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(T2Space (sp46)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1005 («conditional_rule.wedge-t2»
    (X := (Prop)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(T25Space (sp46)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(RegularSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic150 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : NormalSpace (sp46) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1021 fact1591
    («conditional_rule.wedge-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact1582 fact1600
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact1605
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : PreconnectedSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1020 fact1597
    («conditional_rule.wedge-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact1608
    («conditional_rule.wedge-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact1582 fact1650
    («conditional_rule.wedge-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact1652
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact1603
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic9 _ _ _ fact1596 fact1602 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact2153
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : TopologyByExample.HasDispersionPoint (sp46) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1038 fact1580
    Shared01.fact1022 fact1595 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : TopologyByExample.BiconnectedSpace (sp46) :=
  propLogic3 _ _ fact2155 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact1617
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact1630
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(TotallySeparatedSpace TopologyByExample.KnasterTychonoffPlankBouquet)
    :=
  propLogic1 _ _ fact1630 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact2160
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(ZeroDimensionalSpace TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic9 _ _ _ fact1597 fact1606 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact2162
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) :=
  propLogic8 _ _ _ fact1580 fact1630 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact2164 («conditional_rule.wedge-scattered» (X
    := (Prop)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(DiscreteTopology (sp46)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact1582 fact1602 («conditional_rule.wedge-discrete» (X
    := (Prop)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact1582 fact2003 («conditional_rule.wedge-metrizable»
    (X := (Prop)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact1582 fact2010
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1025 fact1627
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(CompactSpace (sp46)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact1582 fact1631 («conditional_rule.wedge-compact» (X
    := (Prop)) (Y := (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ParacompactSpace (sp46) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact1582 Shared01.fact1032 fact1633
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : T0Space (sp60) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact570 Shared01.fact1003
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(T1Space (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : ¬(T2Space (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(T25Space (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic192 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(RegularSpace (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(CompletelyRegularSpace (sp60)) :=
  propLogic192 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : NormalSpace (sp60) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact549 Shared01.fact1021
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : CompletelyNormalSpace (sp60) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact546 Shared01.fact1015
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1033
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : PreconnectedSpace (sp60) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact554 Shared01.fact1020
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : TopologyByExample.HasDispersionPoint (sp60) :=
  propLogic240 _ _ _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact551 Shared01.fact1038
    Shared00.fact535 Shared01.fact1022 («conditional_rule.wedge-dispersion-t1-ultra» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : TopologyByExample.BiconnectedSpace (sp60) :=
  propLogic3 _ _ fact2188 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic186 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(DiscreteTopology (sp60)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic191 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared01.fact1013
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : TopologyByExample.CountablyMetacompactSpace (sp60) :=
  propLogic185 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact556 Shared01.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(CompactSpace (sp60)) :=
  propLogic187 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ParacompactSpace (sp60) :=
  propLogic184 _ _ _ _ _ Shared00.fact561 Shared01.fact1029 Shared00.fact547 Shared01.fact1032
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : T0Space (sp40) :=
  propLogic178 _ _ fact1583 fact1583 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : T1Space (sp40) :=
  propLogic178 _ _ fact1580 fact1580 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : T2Space (sp40) :=
  propLogic178 _ _ fact1579 fact1579 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : T25Space (sp40) :=
  propLogic178 _ _ fact1994 fact1994 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : TopologyByExample.FunctionallyHausdorffSpace (sp40) :=
  propLogic178 _ _ fact1993 fact1993 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : RegularSpace (sp40) :=
  propLogic178 _ _ fact1641 fact1641 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : CompletelyRegularSpace (sp40) :=
  propLogic178 _ _ fact1640 fact1640 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : NormalSpace (sp40) :=
  propLogic178 _ _ fact1591 fact1591 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic179 _ _ fact1600 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic179 _ _ fact1605 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(PreconnectedSpace (sp40)) :=
  have _h4483 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  have _h4484 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  have _h4487 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  have _h4488 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic0 _ _ fact2213 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic179 _ _ fact1652 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic179 _ _ fact1603 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic179 _ _ fact2153 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic0 _ _ fact2212 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact2218 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  have _h4503 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  have _h4504 : Nonempty TopologyByExample.KnasterTychonoffPlankBouquet := condition1581
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : TopologyByExample.TotallyPathDisconnectedSpace (sp40) :=
  propLogic178 _ _ fact1599 fact1599 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic179 _ _ fact1630 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic179 _ _ fact2160 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic179 _ _ fact2162 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic179 _ _ fact2164 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(DiscreteTopology (sp40)) :=
  propLogic179 _ _ fact1602 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic179 _ _ fact2003 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic179 _ _ fact2010 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic178 _ _ fact1627 fact1627 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(CompactSpace (sp40)) :=
  propLogic179 _ _ fact1631 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ParacompactSpace (sp40) :=
  propLogic178 _ _ fact1633 fact1633 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)) (Y :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : T0Space (sp38) :=
  propLogic178 _ _ fact1302 fact1302 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : T1Space (sp38) :=
  propLogic178 _ _ fact1299 fact1299 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : T2Space (sp38) :=
  propLogic178 _ _ fact1298 fact1298 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : T25Space (sp38) :=
  propLogic178 _ _ fact1311 fact1311 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : TopologyByExample.FunctionallyHausdorffSpace (sp38) :=
  propLogic178 _ _ fact1310 fact1310 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : RegularSpace (sp38) :=
  propLogic178 _ _ fact1314 fact1314 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : CompletelyRegularSpace (sp38) :=
  propLogic178 _ _ fact1309 fact1309 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : NormalSpace (sp38) :=
  propLogic178 _ _ fact1307 fact1307 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : CompletelyNormalSpace (sp38) :=
  propLogic178 _ _ fact1306 fact1306 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic179 _ _ fact1319 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ¬(PreconnectedSpace (sp38)) :=
  have _h4549 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  have _h4550 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h4553 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  have _h4554 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact2243 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic179 _ _ fact1329 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic179 _ _ fact1754 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic179 _ _ fact1756 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2242 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact2248 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h4569 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  have _h4570 : Nonempty TopologyByExample.KnasterOmegaOnePlusOneBouquet := condition1300
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : TopologyByExample.TotallyPathDisconnectedSpace (sp38) :=
  propLogic178 _ _ fact1337 fact1337 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic179 _ _ fact1764 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic179 _ _ fact1766 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic179 _ _ fact1768 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic179 _ _ fact1770 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(DiscreteTopology (sp38)) :=
  propLogic179 _ _ fact1753 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic179 _ _ fact1752 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic179 _ _ fact1774 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic178 _ _ fact1348 fact1348 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(CompactSpace (sp38)) :=
  propLogic179 _ _ fact1777 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ParacompactSpace (sp38) :=
  propLogic178 _ _ fact1346 fact1346 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) (Y :=
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : T0Space (sp66) :=
  propLogic105 _ _ fact1583 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : T1Space (sp66) :=
  propLogic105 _ _ fact1580 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.KnasterTychonoffPlankBouquet)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08
