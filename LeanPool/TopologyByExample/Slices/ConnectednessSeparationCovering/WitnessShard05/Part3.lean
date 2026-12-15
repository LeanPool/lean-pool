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
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinNiemytzki
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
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
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : TopologyByExample.PathPreconnectedSpace (sp54) :=
  propLogic5 _ _ _ Shared01.fact240 Shared02.fact529 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : TopologyByExample.ArcConnectedSpace (sp54) :=
  propLogic130 _ _ _ _ Shared02.fact528 Shared01.fact241 Shared01.fact266
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(LocallyConnectedSpace (sp54)) :=
  have _h4985 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4986 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared03.fact723 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(LocallyPathConnectedSpace (sp54)) :=
  have _h4989 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h4990 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared03.fact724 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact2228 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic167 _ _ _ Shared03.fact742 Shared02.fact517
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact2230 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : TopologyByExample.StronglyConnectedSpace (sp54) :=
  propLogic5 _ _ _ Shared03.fact720 Shared02.fact536 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  have _h5001 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5002 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact266 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(TotallyDisconnectedSpace (sp54)) :=
  have _h5005 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5006 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact272 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(TotallySeparatedSpace (sp54)) :=
  have _h5009 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5010 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact273 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(ZeroDimensionalSpace (sp54)) :=
  have _h5013 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5014 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact275 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  have _h5017 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5018 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact271 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(DiscreteTopology (sp54)) :=
  have _h5021 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic28 _ _ Shared01.fact263 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  have _h5024 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5025 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact252 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  have _h5028 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5029 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact253 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic172 _ _ _ _ _ Shared01.fact262 Shared02.fact522
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ¬(CompactSpace (sp54)) :=
  have _h5034 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5035 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic100 _ _ _ Shared01.fact250 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(ParacompactSpace (sp54)) :=
  have _h5038 : Nonempty TopologyByExample.IntegerBroom := condition1058
  propLogic28 _ _ Shared01.fact269 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(T0Space (sp74)) :=
  have _h5041 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5042 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(T1Space (sp74)) :=
  have _h5045 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5046 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(T2Space (sp74)) :=
  have _h5049 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5050 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(T25Space (sp74)) :=
  have _h5053 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5054 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  have _h5057 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5058 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact743 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : RegularSpace (sp74) :=
  propLogic5 _ _ _ Shared03.fact721 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(CompletelyRegularSpace (sp74)) :=
  have _h5063 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5064 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact744 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(NormalSpace (sp74)) :=
  have _h5067 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact727 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(CompletelyNormalSpace (sp74)) :=
  have _h5070 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared01.fact260 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(PerfectlyNormalSpace (sp74)) :=
  have _h5073 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared01.fact270 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : PreconnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact261 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : TopologyByExample.PathPreconnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact240 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : TopologyByExample.ArcConnectedSpace (sp74) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared01.fact241 Shared01.fact266
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(LocallyConnectedSpace (sp74)) :=
  have _h5082 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5083 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact723 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(LocallyPathConnectedSpace (sp74)) :=
  have _h5086 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5087 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact724 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  propLogic0 _ _ fact2258 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic167 _ _ _ Shared03.fact742 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact2260 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : TopologyByExample.StronglyConnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared03.fact720 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  have _h5098 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5099 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact266 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TotallyDisconnectedSpace (sp74)) :=
  have _h5102 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5103 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact272 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(TotallySeparatedSpace (sp74)) :=
  have _h5106 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5107 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact273 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(ZeroDimensionalSpace (sp74)) :=
  have _h5110 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5111 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact275 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  have _h5114 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5115 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact271 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(DiscreteTopology (sp74)) :=
  have _h5118 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared01.fact263 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  have _h5121 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5122 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact252 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  have _h5125 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5126 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact253 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic172 _ _ _ _ _ Shared01.fact262 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(CompactSpace (sp74)) :=
  have _h5131 : Nonempty TopologyByExample.HewittCondensedComb := condition1089
  have _h5132 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared01.fact250 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(ParacompactSpace (sp74)) :=
  have _h5135 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared01.fact269 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittCondensedComb) :=
  propLogic12 _ _ _ Shared03.fact735 Shared01.fact266 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : T0Space (sp20) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact839 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : T1Space (sp20) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact799 Shared03.fact209
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : T2Space (sp20) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact798 Shared03.fact187
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(T25Space (sp20)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(RegularSpace (sp20)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(NormalSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : PreconnectedSpace (sp20) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact820 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic111 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : LocallyConnectedSpace (sp20) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact826 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  have _h5172 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition172
  propLogic110 _ _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared02.fact820 Shared03.fact203
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact2291 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : TopologyByExample.StronglyConnectedSpace (sp20) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared01.fact494 Shared03.fact191
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(DiscreteTopology (sp20)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2300 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared01.fact481 Shared03.fact204
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(CompactSpace (sp20)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(ParacompactSpace (sp20)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared03.fact211 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(T0Space (sp64)) :=
  have _h5201 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5202 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(T1Space (sp64)) :=
  have _h5205 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5206 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(T2Space (sp64)) :=
  have _h5209 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5210 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(T25Space (sp64)) :=
  have _h5213 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5214 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  have _h5217 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5218 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact332 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : RegularSpace (sp64) :=
  propLogic5 _ _ _ Shared02.fact328 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(CompletelyRegularSpace (sp64)) :=
  have _h5223 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5224 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact333 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(NormalSpace (sp64)) :=
  have _h5227 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared02.fact341 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(CompletelyNormalSpace (sp64)) :=
  have _h5230 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared02.fact342 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(PerfectlyNormalSpace (sp64)) :=
  have _h5233 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared02.fact352 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : PreconnectedSpace (sp64) :=
  propLogic5 _ _ _ Shared02.fact337 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h5238 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5239 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact326 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact2316 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : LocallyConnectedSpace (sp64) :=
  propLogic5 _ _ _ Shared02.fact336 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(LocallyPathConnectedSpace (sp64)) :=
  have _h5246 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5247 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact338 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact2319 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic167 _ _ _ Shared02.fact325 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact2321 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : TopologyByExample.StronglyConnectedSpace (sp64) :=
  propLogic5 _ _ _ Shared02.fact331 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  have _h5258 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5259 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(TotallyDisconnectedSpace (sp64)) :=
  have _h5262 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5263 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact353 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TotallySeparatedSpace (sp64)) :=
  have _h5266 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5267 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact357 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h5270 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5271 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact358 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  have _h5274 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5275 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact354 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(DiscreteTopology (sp64)) :=
  have _h5278 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared02.fact344 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  have _h5281 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5282 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact350 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  have _h5285 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5286 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact339 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic172 _ _ _ _ _ Shared02.fact343 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(CompactSpace (sp64)) :=
  have _h5291 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5292 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared02.fact335 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(ParacompactSpace (sp64)) :=
  have _h5295 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared02.fact351 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : T0Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact330 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : T1Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact329 Shared03.fact209
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : T2Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact356 Shared03.fact187
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : T25Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact355 Shared03.fact223
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : RegularSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact328 Shared03.fact190
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(NormalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(CompletelyNormalSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : PreconnectedSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact337 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact326
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact327
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : LocallyConnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact336 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact338
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact348
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h5330 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition172
  propLogic69 _ _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact337 Shared03.fact203
    Shared02.fact347 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact2351 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : TopologyByExample.StronglyConnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact331 Shared03.fact191
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact353
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact357
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact358
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact354
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(DiscreteTopology (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact344
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact339
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact343 Shared03.fact204
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(CompactSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact335
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(ParacompactSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared02.fact346 Shared03.fact211 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : T0Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact533 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(T1Space (sp17)) :=
  propLogic149 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(T2Space (sp17)) :=
  propLogic149 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(T25Space (sp17)) :=
  propLogic149 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact208
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : ¬(RegularSpace (sp17)) :=
  propLogic149 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact194
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(NormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact201
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact202
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact217
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : PreconnectedSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact524 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : TopologyByExample.PathPreconnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact546 Shared03.fact188
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic111 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : LocallyConnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact545 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  have _h5391 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition172
  propLogic110 _ _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact524 Shared03.fact203
    Shared03.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact2381 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : TopologyByExample.StronglyConnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact526 Shared03.fact191
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact220
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact221
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact222
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact205
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact218
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(DiscreteTopology (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact206
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact215
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact198
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact537 Shared03.fact204
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(CompactSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(ParacompactSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared03.fact539 Shared03.fact211 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(T0Space (sp58)) :=
  have _h5420 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5421 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(T1Space (sp58)) :=
  have _h5424 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5425 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(T2Space (sp58)) :=
  have _h5428 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5429 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(T25Space (sp58)) :=
  have _h5432 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5433 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  have _h5436 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5437 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact208 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : RegularSpace (sp58) :=
  propLogic5 _ _ _ Shared03.fact190 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(CompletelyRegularSpace (sp58)) :=
  have _h5442 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5443 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact194 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(NormalSpace (sp58)) :=
  have _h5446 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact201 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(CompletelyNormalSpace (sp58)) :=
  have _h5449 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact202 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h5452 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact217 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : PreconnectedSpace (sp58) :=
  propLogic5 _ _ _ Shared03.fact203 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : TopologyByExample.PathPreconnectedSpace (sp58) :=
  propLogic5 _ _ _ Shared03.fact188 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : TopologyByExample.ArcConnectedSpace (sp58) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared03.fact189 Shared03.fact220
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2408 : LocallyConnectedSpace (sp58) :=
  propLogic5 _ _ _ Shared03.fact197 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2409 : ¬(LocallyPathConnectedSpace (sp58)) :=
  have _h5463 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5464 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact192 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact2409 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic167 _ _ _ Shared03.fact207 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact2411 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : TopologyByExample.StronglyConnectedSpace (sp58) :=
  propLogic5 _ _ _ Shared03.fact191 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  have _h5475 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5476 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact220 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h5479 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5480 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact221 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h5483 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5484 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact222 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h5487 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5488 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact205 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  have _h5491 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5492 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact218 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : ¬(DiscreteTopology (sp58)) :=
  have _h5495 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact206 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  have _h5498 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5499 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact215 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  have _h5502 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5503 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact198 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic172 _ _ _ _ _ Shared03.fact204 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(CompactSpace (sp58)) :=
  have _h5508 : Nonempty TopologyByExample.HewittCondensedBernsteinCone := condition1365
  have _h5509 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ Shared03.fact196 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(ParacompactSpace (sp58)) :=
  have _h5512 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ Shared03.fact216 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone) :=
  propLogic85 _ _ _ _ Shared03.fact187 Shared03.fact197 Shared03.fact207 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : T0Space (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact291 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(T1Space (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared01.fact764
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(T2Space (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact267
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(T25Space (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact283
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact284
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(RegularSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact292
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact279
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(NormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact275
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact276
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact290
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : PreconnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact280 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact289 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : TopologyByExample.ArcConnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact264 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : LocallyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact288 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : LocallyPathConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact285 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  have _h5549 : Nontrivial TopologyByExample.HewittStarDoubledCircle := condition972
  propLogic69 _ _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact280 Shared01.fact747
    Shared01.fact758 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact2442 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : TopologyByExample.StronglyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact270 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact286
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact293
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact295
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact296
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact294
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : ¬(DiscreteTopology (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact282
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact268
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact269
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact281 Shared01.fact750
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(CompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact266
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : ¬(ParacompactSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 Shared01.fact757 Shared03.fact265
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittStarDoubledCircle) :=
  propLogic12 _ _ _ Shared03.fact271 Shared03.fact286 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)))

private theorem fact2457 : TopologyByExample.HasClosedPoint
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  have _h5581 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  propLogic3 _ _ fact2006 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : T0Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact103 fact2007
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : T1Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact95 fact2006
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(T2Space (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact90 («conditional_rule.wedge-t2» (X
    := (CofiniteTopology ℝ)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(T25Space (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(RegularSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(NormalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact101
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : PreconnectedSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact107 fact2068
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic41 _ _ _ fact2068 fact2027 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact120 fact2469
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
  propLogic108 _ _ _ _ fact2068 fact2031 fact2005 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact87 fact2471
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : LocallyConnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact117 fact2028
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : LocallyPathConnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact118 fact2027
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : TopologyByExample.LocallyArcConnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact116 fact2031
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

private theorem condition2476 : Nontrivial
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := by
  have h5619 : Nontrivial TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := inferInstance
  exact h5619

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h5620 : Nontrivial TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
    condition2476
  propLogic69 _ _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact107 fact2068 Shared01.fact115
    («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact2477 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : TopologyByExample.StronglyConnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact94 fact2008
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(DiscreteTopology (sp18)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 fact2457 Shared01.fact110 fact2045
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(CompactSpace (sp18)) :=
  propLogic122 _ _ _ _ _ Shared01.fact114 fact2457 fact2090 («conditional_rule.wedge-compact» (X :=
    (CofiniteTopology ℝ)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(ParacompactSpace (sp18)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 fact2457 fact2048 («conditional_rule.wedge-paracompact»
    (X := (CofiniteTopology ℝ)) (Y := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(T0Space (sp42)) :=
  have _h5649 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5650 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(T1Space (sp42)) :=
  have _h5653 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5654 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(T2Space (sp42)) :=
  have _h5657 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5658 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(T25Space (sp42)) :=
  have _h5661 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5662 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  have _h5665 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5666 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2010 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : RegularSpace (sp42) :=
  propLogic5 _ _ _ fact2003 Shared03.fact704 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(CompletelyRegularSpace (sp42)) :=
  have _h5671 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5672 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2011 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(NormalSpace (sp42)) :=
  have _h5675 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact2017 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(CompletelyNormalSpace (sp42)) :=
  have _h5678 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact2019 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : ¬(PerfectlyNormalSpace (sp42)) :=
  have _h5681 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact2021 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : PreconnectedSpace (sp42) :=
  propLogic5 _ _ _ fact2068 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : TopologyByExample.PathPreconnectedSpace (sp42) :=
  propLogic5 _ _ _ fact2469 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : TopologyByExample.ArcConnectedSpace (sp42) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact2471 fact2070
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : LocallyConnectedSpace (sp42) :=
  propLogic5 _ _ _ fact2028 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : LocallyPathConnectedSpace (sp42) :=
  propLogic5 _ _ _ fact2027 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : TopologyByExample.LocallyArcConnectedSpace (sp42) :=
  have _h5694 : Nontrivial TopologyByExample.HewittCondensedBernsteinNiemytzki.Space :=
    condition2476
  propLogic131 _ _ _ _ fact2471 fact2031 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic167 _ _ _ fact2009 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact2507 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : TopologyByExample.StronglyConnectedSpace (sp42) :=
  propLogic5 _ _ _ fact2008 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  have _h5703 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5704 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2070 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TotallyDisconnectedSpace (sp42)) :=
  have _h5707 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5708 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2074 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(TotallySeparatedSpace (sp42)) :=
  have _h5711 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5712 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2076 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(ZeroDimensionalSpace (sp42)) :=
  have _h5715 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5716 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2078 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  have _h5719 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5720 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2080 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(DiscreteTopology (sp42)) :=
  have _h5723 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact2069 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  have _h5726 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5727 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2084 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  have _h5730 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5731 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2086 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic172 _ _ _ _ _ fact2045 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : ¬(CompactSpace (sp42)) :=
  have _h5736 : Nonempty TopologyByExample.HewittCondensedBernsteinNiemytzki.Space := condition2023
  have _h5737 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic100 _ _ _ fact2090 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(ParacompactSpace (sp42)) :=
  have _h5740 : Nonempty (WithTopology Bool ⊤) := condition306
  propLogic28 _ _ fact2048 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic53 _ _ _ _ fact2006 fact2028 fact2014 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) :=
  propLogic1 _ _ fact2521 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : T0Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact1152 Shared02.fact330 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : T1Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact1165 Shared02.fact329 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : T2Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact1141 Shared02.fact356 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : T25Space (sp51) :=
  propLogic137 _ _ _ Shared03.fact1173 Shared02.fact355 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact332 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : RegularSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact1143 Shared02.fact328 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : ¬(CompletelyRegularSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact333 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : ¬(NormalSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact341 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact342 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact352 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

private theorem condition2533 : Nonempty TopologyByExample.OmegaOne := by
  have h5767 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h5767

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(PreconnectedSpace (sp51)) :=
  have _h5768 : Nonempty TopologyByExample.OmegaOne := condition2533
  have _h5769 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  have _h5772 : Nonempty TopologyByExample.OmegaOne := condition2533
  have _h5773 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact2535 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact338 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact348 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic0 _ _ fact2534 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact2540 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h5788 : Nonempty TopologyByExample.OmegaOne := condition2533
  have _h5789 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : TopologyByExample.TotallyPathDisconnectedSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact1170 Shared02.fact324
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact353 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact357 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact358 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact354 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ¬(DiscreteTopology (sp51)) :=
  propLogic93 _ _ _ Shared02.fact344 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact350 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact339 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic137 _ _ _ Shared03.fact1149 Shared02.fact343
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(CompactSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact335 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(ParacompactSpace (sp51)) :=
  propLogic93 _ _ _ Shared02.fact351 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : T0Space (sp34) :=
  propLogic178 _ _ Shared02.fact330 Shared02.fact330 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : T1Space (sp34) :=
  propLogic178 _ _ Shared02.fact329 Shared02.fact329 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : T2Space (sp34) :=
  propLogic178 _ _ Shared02.fact356 Shared02.fact356 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : T25Space (sp34) :=
  propLogic178 _ _ Shared02.fact355 Shared02.fact355 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact332 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : RegularSpace (sp34) :=
  propLogic178 _ _ Shared02.fact328 Shared02.fact328 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact333 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : ¬(NormalSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact341 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact342 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact352 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(PreconnectedSpace (sp34)) :=
  have _h5834 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5835 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  have _h5838 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5839 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic0 _ _ fact2565 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : LocallyConnectedSpace (sp34) :=
  propLogic178 _ _ Shared02.fact336 Shared02.fact336 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact338 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact348 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact2564 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic8 _ _ _ fact2567 fact2565 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  have _h5854 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  have _h5855 : Nonempty TopologyByExample.HewittBernsteinTPD.Space := condition43
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : TopologyByExample.TotallyPathDisconnectedSpace (sp34) :=
  propLogic178 _ _ Shared02.fact324 Shared02.fact324
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact353 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact357 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact358 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact354 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ¬(DiscreteTopology (sp34)) :=
  propLogic179 _ _ Shared02.fact344 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact350 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact339 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic178 _ _ Shared02.fact343 Shared02.fact343 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : ¬(CompactSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact335 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : ¬(ParacompactSpace (sp34)) :=
  propLogic179 _ _ Shared02.fact351 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : T0Space (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact122 Shared02.fact330
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : T1Space (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact110 Shared02.fact329
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : T2Space (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact108 Shared02.fact356
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : T25Space (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact133 Shared02.fact355
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact332
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : RegularSpace (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact129 Shared02.fact328
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact333
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : ¬(NormalSpace (sp10)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact342
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact352
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : PreconnectedSpace (sp10) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact113 Shared02.fact337
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : LocallyConnectedSpace (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact123 Shared02.fact336
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h5912 : Nontrivial TopologyByExample.HewittBernsteinTPD.Space := condition111
  propLogic69 _ _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact113 Shared02.fact337
    Shared02.fact124 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact2600 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : TopologyByExample.TotallyPathDisconnectedSpace (sp10) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact93 Shared02.fact324
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ¬(DiscreteTopology (sp10)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact350
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact115 Shared02.fact343
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(CompactSpace (sp10)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(ParacompactSpace (sp10)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared02.fact346 Shared02.fact351
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

private theorem fact2614 : ¬(IndiscreteTopology TopologyByExample.HewittBernsteinTPD.Space) :=
  propLogic0 _ _ Shared02.fact326 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)))

private theorem fact2615 : ¬(PreirreducibleSpace TopologyByExample.HewittBernsteinTPD.Space) :=
  propLogic38 _ _ _ Shared02.fact328 fact2614 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space) :=
  propLogic53 _ _ _ _ Shared02.fact329 Shared02.fact336 fact2615 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic182 _ _ _ Shared03.fact280 fact2456
    («conditional_rule.open-extension-biconnected-reflection» (X :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : TopologyByExample.StronglyConnectedSpace (sp52) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : T0Space (sp76) :=
  propLogic14 _ _ Shared03.fact182 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : ¬(T1Space (sp76)) :=
  have _h5953 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : ¬(T2Space (sp76)) :=
  have _h5956 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : ¬(T25Space (sp76)) :=
  have _h5959 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp76)) :=
  have _h5962 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(RegularSpace (sp76)) :=
  have _h5965 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(CompletelyRegularSpace (sp76)) :=
  have _h5968 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : NormalSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(CompletelyNormalSpace (sp76)) :=
  propLogic13 _ _ Shared03.fact167 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(PerfectlyNormalSpace (sp76)) :=
  have _h5975 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : PreconnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : TopologyByExample.PathPreconnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : TopologyByExample.ArcConnectedSpace (sp76) :=
  propLogic91 _ _ _ Shared03.fact154 Shared03.fact184
    («conditional_rule.open-extension-nonconstant-path-arc-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : LocallyConnectedSpace (sp76) :=
  propLogic14 _ _ Shared03.fact178 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : LocallyPathConnectedSpace (sp76) :=
  propLogic14 _ _ Shared03.fact177 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : TopologyByExample.LocallyArcConnectedSpace (sp76) :=
  propLogic90 _ _ _ Shared03.fact176 fact2631
    («conditional_rule.open-extension-locally-arc-connected» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic182 _ _ _ Shared03.fact169 Shared03.fact157
    («conditional_rule.open-extension-biconnected-reflection» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2636 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic62 _ _ Shared03.fact183 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2637 : TopologyByExample.StronglyConnectedSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2638 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  have _h5996 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : ¬(TotallyDisconnectedSpace (sp76)) :=
  have _h5999 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : ¬(TotallySeparatedSpace (sp76)) :=
  have _h6002 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(ZeroDimensionalSpace (sp76)) :=
  have _h6005 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2642 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic13 _ _ Shared03.fact181 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ¬(DiscreteTopology (sp76)) :=
  have _h6010 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  have _h6013 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  have _h6016 : Nonempty TopologyByExample.HalfDisc := condition401
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)))

private theorem fact2646 : TopologyByExample.CountablyParacompactSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic3 _ _ fact2646 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : CompactSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.HalfDisc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ParacompactSpace (sp76) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (TopologyByExample.HalfDisc)))
-- 100000010000000000000000000000: sum(gao-space, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness12 : (T0Space ((TopologyByExample.Gao.Space) ⊕ (ℚ))) ∧ (¬(T1Space
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(T2Space ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(T25Space ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(RegularSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (NormalSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Gao.Space) ⊕
    (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) ⊕
    (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧
    (¬(CompactSpace ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Gao.Space) ⊕ (ℚ)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6,
    fact7, fact8, fact9, fact12, fact13, fact14, fact15, fact16, fact17, fact18, fact19, fact20,
    fact21, fact22, fact23, fact24, fact25, fact26, fact27, fact28, fact29, fact30, fact31⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises12 : Core.studyRow ((TopologyByExample.Gao.Space) ⊕ (ℚ)) = (fun i ↦ (129 :
    Nat).testBit i.val) :=
  Core.mk_realises 129 (dec_true fact0) (dec_false fact1) (dec_false fact2) (dec_false fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_true fact7) (dec_false fact8)
    (dec_false fact9) (dec_false fact12) (dec_false fact13) (dec_false fact14) (dec_false fact15)
    (dec_false fact16) (dec_false fact17) (dec_false fact18) (dec_false fact19) (dec_false fact20)
    (dec_false fact21) (dec_false fact22) (dec_false fact23) (dec_false fact24) (dec_false fact25)
    (dec_false fact26) (dec_false fact27) (dec_false fact28) (dec_false fact29) (dec_false fact30)
    (dec_false fact31)

/-- Existence of the indicated topological profile. -/
theorem existsRow12 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (129 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) ⊕ (ℚ)), inferInstance, realises12⟩
-- 111100000000010000000000000000: sum(radial-plane, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness72 : (T0Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompactSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact32, fact33, fact34, fact35, fact36,
    fact37, fact38, fact39, fact40, fact41, fact44, fact45, fact46, fact47, fact48, fact49, fact50,
    fact52, fact53, fact51, fact54, fact55, fact56, fact57, fact58, fact59, fact60, fact61, fact62,
    fact63⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises72 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (8207 : Nat).testBit i.val) :=
  Core.mk_realises 8207 (dec_true fact32) (dec_true fact33) (dec_true fact34) (dec_true fact35)
    (dec_false fact36) (dec_false fact37) (dec_false fact38) (dec_false fact39) (dec_false fact40)
    (dec_false fact41) (dec_false fact44) (dec_false fact45) (dec_false fact46) (dec_true fact47)
    (dec_false fact48) (dec_false fact49) (dec_false fact50) (dec_false fact52) (dec_false fact53)
    (dec_false fact51) (dec_false fact54) (dec_false fact55) (dec_false fact56) (dec_false fact57)
    (dec_false fact58) (dec_false fact59) (dec_false fact60) (dec_false fact61) (dec_false fact62)
    (dec_false fact63)

/-- Existence of the indicated topological profile. -/
theorem existsRow72 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8207 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance,
    realises72⟩
-- 000000010000010000000000000000: sum(gao-space, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness79 : (¬(T0Space ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (NormalSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (LocallyConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Gao.Space) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)))) := ⟨fact64, fact65, fact66, fact67,
    fact68, fact69, fact70, fact71, fact72, fact73, fact75, fact76, fact77, fact78, fact79, fact80,
    fact81, fact82, fact83, fact84, fact85, fact86, fact87, fact88, fact89, fact90, fact91, fact92,
    fact93, fact94⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises79 : Core.studyRow ((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)) = (fun i
    ↦ (8320 : Nat).testBit i.val) :=
  Core.mk_realises 8320 (dec_false fact64) (dec_false fact65) (dec_false fact66) (dec_false fact67)
    (dec_false fact68) (dec_false fact69) (dec_false fact70) (dec_true fact71) (dec_false fact72)
    (dec_false fact73) (dec_false fact75) (dec_false fact76) (dec_false fact77) (dec_true fact78)
    (dec_false fact79) (dec_false fact80) (dec_false fact81) (dec_false fact82) (dec_false fact83)
    (dec_false fact84) (dec_false fact85) (dec_false fact86) (dec_false fact87) (dec_false fact88)
    (dec_false fact89) (dec_false fact90) (dec_false fact91) (dec_false fact92) (dec_false fact93)
    (dec_false fact94)

/-- Existence of the indicated topological profile. -/
theorem existsRow79 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8320 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) ⊕ (WithTopology (ℝ) ⊤)), inferInstance, realises79⟩
-- 111100000010010000000000000000: wedge(radial-plane, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness91 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact95, fact96, fact97, fact98, fact99,
    fact100, fact101, fact102, fact103, fact104, fact105, fact106, fact107, fact108, fact109,
    fact110, fact112, fact113, fact114, fact115, fact116, fact117, fact118, fact119, fact120,
    fact121, fact122, fact123, fact124, fact125⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises91 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (9231
    : Nat).testBit i.val) :=
  Core.mk_realises 9231 (dec_true fact95) (dec_true fact96) (dec_true fact97) (dec_true fact98)
    (dec_false fact99) (dec_false fact100) (dec_false fact101) (dec_false fact102) (dec_false
    fact103) (dec_false fact104) (dec_true fact105) (dec_false fact106) (dec_false fact107)
    (dec_true fact108) (dec_false fact109) (dec_false fact110) (dec_false fact112) (dec_false
    fact113) (dec_false fact114) (dec_false fact115) (dec_false fact116) (dec_false fact117)
    (dec_false fact118) (dec_false fact119) (dec_false fact120) (dec_false fact121) (dec_false
    fact122) (dec_false fact123) (dec_false fact124) (dec_false fact125)

/-- Existence of the indicated topological profile. -/
theorem existsRow91 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9231 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance, realises91⟩
-- 100000000011110000000000000000: product(gao-space, radial-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness118 : (T0Space ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane))) ∧
    (¬(T1Space ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧ (¬(T2Space
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧ (¬(T25Space
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(RegularSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(NormalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (PreconnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane))) ∧ (LocallyConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Gao.Space)
    × (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)))) := ⟨fact126, fact127,
    fact128, fact129, fact130, fact131, fact132, fact133, fact134, fact135, fact136, fact137,
    fact138, fact139, fact140, fact141, fact142, fact143, fact144, fact145, fact146, fact147,
    fact148, fact149, fact150, fact151, fact152, fact153, fact154, fact155⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises118 : Core.studyRow ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.RadialPlane)) = (fun i ↦ (15361 : Nat).testBit i.val) :=
  Core.mk_realises 15361 (dec_true fact126) (dec_false fact127) (dec_false fact128) (dec_false
    fact129) (dec_false fact130) (dec_false fact131) (dec_false fact132) (dec_false fact133)
    (dec_false fact134) (dec_false fact135) (dec_true fact136) (dec_true fact137) (dec_true
    fact138) (dec_true fact139) (dec_false fact140) (dec_false fact141) (dec_false fact142)
    (dec_false fact143) (dec_false fact144) (dec_false fact145) (dec_false fact146) (dec_false
    fact147) (dec_false fact148) (dec_false fact149) (dec_false fact150) (dec_false fact151)
    (dec_false fact152) (dec_false fact153) (dec_false fact154) (dec_false fact155)

/-- Existence of the indicated topological profile. -/
theorem existsRow118 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15361
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) × (TopologyByExample.RadialPlane)), inferInstance, realises118⟩
-- 111100000011110000000000000000: wedge(radial-plane, hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness121 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact156, fact157, fact158, fact159,
    fact160, fact161, fact162, fact163, fact164, fact165, fact166, fact167, fact168, fact169,
    fact170, fact171, fact173, fact174, fact175, fact176, fact177, fact178, fact179, fact180,
    fact181, fact182, fact183, fact184, fact185, fact186⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises121 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦
    (15375 : Nat).testBit i.val) :=
  Core.mk_realises 15375 (dec_true fact156) (dec_true fact157) (dec_true fact158) (dec_true
    fact159) (dec_false fact160) (dec_false fact161) (dec_false fact162) (dec_false fact163)
    (dec_false fact164) (dec_false fact165) (dec_true fact166) (dec_true fact167) (dec_true
    fact168) (dec_true fact169) (dec_false fact170) (dec_false fact171) (dec_false fact173)
    (dec_false fact174) (dec_false fact175) (dec_false fact176) (dec_false fact177) (dec_false
    fact178) (dec_false fact179) (dec_false fact180) (dec_false fact181) (dec_false fact182)
    (dec_false fact183) (dec_false fact184) (dec_false fact185) (dec_false fact186)

/-- Existence of the indicated topological profile. -/
theorem existsRow121 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15375
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises121⟩
-- 000000010011110000000000000000: wedge( rudin-arc-space, indiscrete-loop-blowup( open-extension(
--   product( gao-space, indiscrete-reals))))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness128 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))))) := ⟨fact190, fact192, fact199,
    fact201, fact203, fact204, fact207, fact210, fact214, fact217, fact220, fact223, fact228,
    fact232, fact236, fact238, fact242, fact243, fact245, fact247, fact249, fact251, fact253,
    fact255, fact257, fact259, fact261, fact262, fact263, fact264⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises128 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))) =
    (fun i ↦ (15488 : Nat).testBit i.val) :=
  Core.mk_realises 15488 (dec_false fact190) (dec_false fact192) (dec_false fact199) (dec_false
    fact201) (dec_false fact203) (dec_false fact204) (dec_false fact207) (dec_true fact210)
    (dec_false fact214) (dec_false fact217) (dec_true fact220) (dec_true fact223) (dec_true
    fact228) (dec_true fact232) (dec_false fact236) (dec_false fact238) (dec_false fact242)
    (dec_false fact243) (dec_false fact245) (dec_false fact247) (dec_false fact249) (dec_false
    fact251) (dec_false fact253) (dec_false fact255) (dec_false fact257) (dec_false fact259)
    (dec_false fact261) (dec_false fact262) (dec_false fact263) (dec_false fact264)

/-- Existence of the indicated topological profile. -/
theorem existsRow128 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15488
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))))), inferInstance, realises128⟩
-- 110000000000011000000000000000: sum(radial-plane, hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness138 : (T0Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (T1Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(T2Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T25Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) := ⟨fact265,
    fact266, fact267, fact268, fact269, fact270, fact271, fact272, fact273, fact274, fact276,
    fact277, fact278, fact279, fact280, fact281, fact282, fact284, fact285, fact283, fact286,
    fact287, fact288, fact289, fact290, fact291, fact292, fact293, fact294, fact295⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises138 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.HewittStarDoubledCircle)) = (fun i ↦ (24579 : Nat).testBit i.val) :=
  Core.mk_realises 24579 (dec_true fact265) (dec_true fact266) (dec_false fact267) (dec_false
    fact268) (dec_false fact269) (dec_false fact270) (dec_false fact271) (dec_false fact272)
    (dec_false fact273) (dec_false fact274) (dec_false fact276) (dec_false fact277) (dec_false
    fact278) (dec_true fact279) (dec_true fact280) (dec_false fact281) (dec_false fact282)
    (dec_false fact284) (dec_false fact285) (dec_false fact283) (dec_false fact286) (dec_false
    fact287) (dec_false fact288) (dec_false fact289) (dec_false fact290) (dec_false fact291)
    (dec_false fact292) (dec_false fact293) (dec_false fact294) (dec_false fact295)

/-- Existence of the indicated topological profile. -/
theorem existsRow138 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24579
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.HewittStarDoubledCircle)), inferInstance,
    realises138⟩
-- 000001000000011000000000000000: sum(indiscrete-pair, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness139 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PreconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact296, fact297,
    fact298, fact299, fact300, fact301, fact302, fact303, fact304, fact305, fact308, fact309,
    fact310, fact311, fact312, fact313, fact314, fact315, fact316, fact317, fact318, fact319,
    fact320, fact321, fact322, fact323, fact324, fact325, fact326, fact327⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises139 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (24608 : Nat).testBit i.val) :=
  Core.mk_realises 24608 (dec_false fact296) (dec_false fact297) (dec_false fact298) (dec_false
    fact299) (dec_false fact300) (dec_true fact301) (dec_false fact302) (dec_false fact303)
    (dec_false fact304) (dec_false fact305) (dec_false fact308) (dec_false fact309) (dec_false
    fact310) (dec_true fact311) (dec_true fact312) (dec_false fact313) (dec_false fact314)
    (dec_false fact315) (dec_false fact316) (dec_false fact317) (dec_false fact318) (dec_false
    fact319) (dec_false fact320) (dec_false fact321) (dec_false fact322) (dec_false fact323)
    (dec_false fact324) (dec_false fact325) (dec_false fact326) (dec_false fact327)

/-- Existence of the indicated topological profile. -/
theorem existsRow139 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24608
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)), inferInstance,
    realises139⟩
-- 000001000011011000000000000000: indiscrete-tail-blowup(hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness150 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)))) :=
    ⟨fact328, fact329, fact332, fact333, fact334, fact335, fact336, fact337, fact338, fact339,
    fact340, fact330, fact331, fact341, fact342, fact343, fact344, fact345, fact346, fact347,
    fact348, fact349, fact350, fact351, fact354, fact355, fact356, fact357, fact358, fact359⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises150 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (27680 : Nat).testBit i.val) :=
  Core.mk_realises 27680 (dec_false fact328) (dec_false fact329) (dec_false fact332) (dec_false
    fact333) (dec_false fact334) (dec_true fact335) (dec_false fact336) (dec_false fact337)
    (dec_false fact338) (dec_false fact339) (dec_true fact340) (dec_true fact330) (dec_false
    fact331) (dec_true fact341) (dec_true fact342) (dec_false fact343) (dec_false fact344)
    (dec_false fact345) (dec_false fact346) (dec_false fact347) (dec_false fact348) (dec_false
    fact349) (dec_false fact350) (dec_false fact351) (dec_false fact354) (dec_false fact355)
    (dec_false fact356) (dec_false fact357) (dec_false fact358) (dec_false fact359)

/-- Existence of the indicated topological profile. -/
theorem existsRow150 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27680
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedRudinArc)),
    inferInstance, realises150⟩
-- 000001000011111000000000000000: indiscrete-loop-blowup(hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness161 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)))) :=
    ⟨fact360, fact361, fact364, fact365, fact366, fact367, fact368, fact369, fact370, fact371,
    fact372, fact373, fact374, fact375, fact362, fact363, fact376, fact377, fact378, fact379,
    fact380, fact381, fact382, fact383, fact385, fact386, fact387, fact388, fact389, fact390⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises161 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (31776 : Nat).testBit i.val) :=
  Core.mk_realises 31776 (dec_false fact360) (dec_false fact361) (dec_false fact364) (dec_false
    fact365) (dec_false fact366) (dec_true fact367) (dec_false fact368) (dec_false fact369)
    (dec_false fact370) (dec_false fact371) (dec_true fact372) (dec_true fact373) (dec_true
    fact374) (dec_true fact375) (dec_true fact362) (dec_false fact363) (dec_false fact376)
    (dec_false fact377) (dec_false fact378) (dec_false fact379) (dec_false fact380) (dec_false
    fact381) (dec_false fact382) (dec_false fact383) (dec_false fact385) (dec_false fact386)
    (dec_false fact387) (dec_false fact388) (dec_false fact389) (dec_false fact390)

/-- Existence of the indicated topological profile. -/
theorem existsRow161 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31776
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedRudinArc)),
    inferInstance, realises161⟩
-- 111100000000011100000000000000: sum(half-disc, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness173 : (T0Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T25Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(RegularSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact391, fact392, fact393, fact394, fact395,
    fact396, fact397, fact398, fact399, fact400, fact402, fact403, fact404, fact405, fact406,
    fact407, fact408, fact410, fact411, fact409, fact412, fact413, fact414, fact415, fact416,
    fact417, fact418, fact419, fact420, fact421⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises173 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (57359 : Nat).testBit i.val) :=
  Core.mk_realises 57359 (dec_true fact391) (dec_true fact392) (dec_true fact393) (dec_true
    fact394) (dec_false fact395) (dec_false fact396) (dec_false fact397) (dec_false fact398)
    (dec_false fact399) (dec_false fact400) (dec_false fact402) (dec_false fact403) (dec_false
    fact404) (dec_true fact405) (dec_true fact406) (dec_true fact407) (dec_false fact408)
    (dec_false fact410) (dec_false fact411) (dec_false fact409) (dec_false fact412) (dec_false
    fact413) (dec_false fact414) (dec_false fact415) (dec_false fact416) (dec_false fact417)
    (dec_false fact418) (dec_false fact419) (dec_false fact420) (dec_false fact421)

/-- Existence of the indicated topological profile. -/
theorem existsRow173 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57359
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittCondensedRudinArc)), inferInstance,
    realises173⟩
-- 000001000000011100000000000000: sum(double-pointed-reals, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness175 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(CompletelyRegularSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyPathConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc))))
    := ⟨fact422, fact423, fact424, fact425, fact426, fact427, fact428, fact429, fact430, fact431,
    fact434, fact435, fact436, fact437, fact438, fact439, fact440, fact442, fact443, fact444,
    fact445, fact446, fact447, fact448, fact449, fact450, fact451, fact452, fact453, fact454⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises175 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (57376 : Nat).testBit i.val) :=
  Core.mk_realises 57376 (dec_false fact422) (dec_false fact423) (dec_false fact424) (dec_false
    fact425) (dec_false fact426) (dec_true fact427) (dec_false fact428) (dec_false fact429)
    (dec_false fact430) (dec_false fact431) (dec_false fact434) (dec_false fact435) (dec_false
    fact436) (dec_true fact437) (dec_true fact438) (dec_true fact439) (dec_false fact440)
    (dec_false fact442) (dec_false fact443) (dec_false fact444) (dec_false fact445) (dec_false
    fact446) (dec_false fact447) (dec_false fact448) (dec_false fact449) (dec_false fact450)
    (dec_false fact451) (dec_false fact452) (dec_false fact453) (dec_false fact454)

/-- Existence of the indicated topological profile. -/
theorem existsRow175 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57376
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedRudinArc)), inferInstance,
    realises175⟩
-- 111101000000011100000000000000: sum(hewitt-condensed-rudin-arc, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness176 : (T0Space ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (T2Space ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T25Space
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedRudinArc)
    ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc))))
    := ⟨fact455, fact456, fact457, fact458, fact459, fact460, fact461, fact462, fact463, fact464,
    fact465, fact466, fact467, fact468, fact469, fact470, fact471, fact473, fact474, fact472,
    fact475, fact476, fact477, fact478, fact479, fact480, fact481, fact482, fact483, fact484⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises176 : Core.studyRow ((TopologyByExample.HewittCondensedRudinArc) ⊕
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (57391 : Nat).testBit i.val) :=
  Core.mk_realises 57391 (dec_true fact455) (dec_true fact456) (dec_true fact457) (dec_true
    fact458) (dec_false fact459) (dec_true fact460) (dec_false fact461) (dec_false fact462)
    (dec_false fact463) (dec_false fact464) (dec_false fact465) (dec_false fact466) (dec_false
    fact467) (dec_true fact468) (dec_true fact469) (dec_true fact470) (dec_false fact471)
    (dec_false fact473) (dec_false fact474) (dec_false fact472) (dec_false fact475) (dec_false
    fact476) (dec_false fact477) (dec_false fact478) (dec_false fact479) (dec_false fact480)
    (dec_false fact481) (dec_false fact482) (dec_false fact483) (dec_false fact484)

/-- Existence of the indicated topological profile. -/
theorem existsRow176 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57391
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedRudinArc) ⊕ (TopologyByExample.HewittCondensedRudinArc)),
    inferInstance, realises176⟩
-- 111100000011111100000000000000: wedge(half-disc, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness195 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact485, fact486, fact487, fact488, fact489,
    fact490, fact491, fact492, fact493, fact494, fact495, fact496, fact497, fact498, fact499,
    fact500, fact503, fact504, fact505, fact506, fact507, fact508, fact509, fact510, fact511,
    fact512, fact513, fact514, fact515, fact516⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises195 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (64527 :
    Nat).testBit i.val) :=
  Core.mk_realises 64527 (dec_true fact485) (dec_true fact486) (dec_true fact487) (dec_true
    fact488) (dec_false fact489) (dec_false fact490) (dec_false fact491) (dec_false fact492)
    (dec_false fact493) (dec_false fact494) (dec_true fact495) (dec_true fact496) (dec_true
    fact497) (dec_true fact498) (dec_true fact499) (dec_true fact500) (dec_false fact503)
    (dec_false fact504) (dec_false fact505) (dec_false fact506) (dec_false fact507) (dec_false
    fact508) (dec_false fact509) (dec_false fact510) (dec_false fact511) (dec_false fact512)
    (dec_false fact513) (dec_false fact514) (dec_false fact515) (dec_false fact516)

/-- Existence of the indicated topological profile. -/
theorem existsRow195 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64527
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises195⟩
-- 000001000011111100000000000000: product(double-pointed-reals, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness197 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(CompletelyRegularSpace ((ℝ × WithTopology
    Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace ((ℝ × WithTopology
    Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace ((ℝ ×
    WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (PreconnectedSpace ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc))) ∧
    (TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyConnectedSpace
    ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc))) ∧
    (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ
    × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology
    Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤)
    × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc))))
    := ⟨fact517, fact518, fact519, fact520, fact521, fact522, fact523, fact524, fact525, fact526,
    fact527, fact528, fact529, fact530, fact531, fact532, fact533, fact534, fact535, fact536,
    fact537, fact538, fact539, fact540, fact541, fact542, fact543, fact544, fact545, fact546⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises197 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ×
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (64544 : Nat).testBit i.val) :=
  Core.mk_realises 64544 (dec_false fact517) (dec_false fact518) (dec_false fact519) (dec_false
    fact520) (dec_false fact521) (dec_true fact522) (dec_false fact523) (dec_false fact524)
    (dec_false fact525) (dec_false fact526) (dec_true fact527) (dec_true fact528) (dec_true
    fact529) (dec_true fact530) (dec_true fact531) (dec_true fact532) (dec_false fact533)
    (dec_false fact534) (dec_false fact535) (dec_false fact536) (dec_false fact537) (dec_false
    fact538) (dec_false fact539) (dec_false fact540) (dec_false fact541) (dec_false fact542)
    (dec_false fact543) (dec_false fact544) (dec_false fact545) (dec_false fact546)

/-- Existence of the indicated topological profile. -/
theorem existsRow197 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64544
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) × (TopologyByExample.HewittCondensedRudinArc)), inferInstance,
    realises197⟩
-- 111101000011111100000000000000: uniform-cone(hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness198 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact547, fact548, fact549, fact550, fact551,
    fact552, fact553, fact554, fact555, fact556, fact558, fact557, fact559, fact560, fact561,
    fact562, fact563, fact564, fact565, fact568, fact569, fact570, fact571, fact572, fact567,
    fact566, fact573, fact574, fact575, fact576⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises198 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (64559 : Nat).testBit i.val) :=
  Core.mk_realises 64559 (dec_true fact547) (dec_true fact548) (dec_true fact549) (dec_true
    fact550) (dec_false fact551) (dec_true fact552) (dec_false fact553) (dec_false fact554)
    (dec_false fact555) (dec_false fact556) (dec_true fact558) (dec_true fact557) (dec_true
    fact559) (dec_true fact560) (dec_true fact561) (dec_true fact562) (dec_false fact563)
    (dec_false fact564) (dec_false fact565) (dec_false fact568) (dec_false fact569) (dec_false
    fact570) (dec_false fact571) (dec_false fact572) (dec_false fact567) (dec_false fact566)
    (dec_false fact573) (dec_false fact574) (dec_false fact575) (dec_false fact576)

/-- Existence of the indicated topological profile. -/
theorem existsRow198 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (64559
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.HewittCondensedRudinArc)), inferInstance,
    realises198⟩
-- 000001000011100000100000000000: product( wedge( hewitt-condensed-rudin-arc,
--   hewitt-condensed-comb), indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness233 : (¬(T0Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧ (RegularSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)))) := ⟨fact578, fact579, fact580, fact581, fact582, fact583, fact585,
    fact587, fact589, fact591, fact592, fact593, fact595, fact596, fact597, fact598, fact601,
    fact602, fact603, fact604, fact605, fact606, fact608, fact609, fact610, fact611, fact612,
    fact613, fact615, fact617⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises233 : Core.studyRow ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb)) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (269344 : Nat).testBit i.val) :=
  Core.mk_realises 269344 (dec_false fact578) (dec_false fact579) (dec_false fact580) (dec_false
    fact581) (dec_false fact582) (dec_true fact583) (dec_false fact585) (dec_false fact587)
    (dec_false fact589) (dec_false fact591) (dec_true fact592) (dec_true fact593) (dec_true
    fact595) (dec_false fact596) (dec_false fact597) (dec_false fact598) (dec_false fact601)
    (dec_false fact602) (dec_true fact603) (dec_false fact604) (dec_false fact605) (dec_false
    fact606) (dec_false fact608) (dec_false fact609) (dec_false fact610) (dec_false fact611)
    (dec_false fact612) (dec_false fact613) (dec_false fact615) (dec_false fact617)

/-- Existence of the indicated topological profile. -/
theorem existsRow233 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269344
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb)) × (WithTopology Bool ⊤)), inferInstance, realises233⟩
-- 111101000011100000100000000000: wedge(hewitt-condensed-comb, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness234 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact618, fact619, fact620, fact621, fact622,
    fact623, fact624, fact625, fact626, fact627, fact628, fact629, fact630, fact631, fact632,
    fact633, fact634, fact635, fact636, fact637, fact638, fact639, fact640, fact641, fact642,
    fact643, fact644, fact645, fact646, fact647⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises234 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦
    (269359 : Nat).testBit i.val) :=
  Core.mk_realises 269359 (dec_true fact618) (dec_true fact619) (dec_true fact620) (dec_true
    fact621) (dec_false fact622) (dec_true fact623) (dec_false fact624) (dec_false fact625)
    (dec_false fact626) (dec_false fact627) (dec_true fact628) (dec_true fact629) (dec_true
    fact630) (dec_false fact631) (dec_false fact632) (dec_false fact633) (dec_false fact634)
    (dec_false fact635) (dec_true fact636) (dec_false fact637) (dec_false fact638) (dec_false
    fact639) (dec_false fact640) (dec_false fact641) (dec_false fact642) (dec_false fact643)
    (dec_false fact644) (dec_false fact645) (dec_false fact646) (dec_false fact647)

/-- Existence of the indicated topological profile. -/
theorem existsRow234 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (269359
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises234⟩
-- 111000000010010000100000000000: wedge(kirch-space, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness242 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)))) := ⟨fact648, fact649, fact650, fact651, fact652,
    fact653, fact654, fact655, fact656, fact657, fact658, fact659, fact660, fact661, fact662,
    fact663, fact664, fact665, fact666, fact667, fact668, fact669, fact670, fact671, fact672,
    fact673, fact674, fact675, fact676, fact677⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises242 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedRudinArc)) = (fun i ↦ (271367
    : Nat).testBit i.val) :=
  Core.mk_realises 271367 (dec_true fact648) (dec_true fact649) (dec_true fact650) (dec_false
    fact651) (dec_false fact652) (dec_false fact653) (dec_false fact654) (dec_false fact655)
    (dec_false fact656) (dec_false fact657) (dec_true fact658) (dec_false fact659) (dec_false
    fact660) (dec_true fact661) (dec_false fact662) (dec_false fact663) (dec_false fact664)
    (dec_false fact665) (dec_true fact666) (dec_false fact667) (dec_false fact668) (dec_false
    fact669) (dec_false fact670) (dec_false fact671) (dec_false fact672) (dec_false fact673)
    (dec_false fact674) (dec_false fact675) (dec_false fact676) (dec_false fact677)

/-- Existence of the indicated topological profile. -/
theorem existsRow242 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271367
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises242⟩
-- 111101000010010000100000000000: wedge(hewitt-bernstein-tpd, hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness245 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)))) :=
    ⟨fact678, fact679, fact680, fact681, fact682, fact683, fact684, fact685, fact686, fact687,
    fact688, fact689, fact690, fact691, fact692, fact693, fact694, fact695, fact696, fact697,
    fact698, fact699, fact700, fact701, fact702, fact703, fact704, fact705, fact706, fact707⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises245 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedRudinArc)) =
    (fun i ↦ (271407 : Nat).testBit i.val) :=
  Core.mk_realises 271407 (dec_true fact678) (dec_true fact679) (dec_true fact680) (dec_true
    fact681) (dec_false fact682) (dec_true fact683) (dec_false fact684) (dec_false fact685)
    (dec_false fact686) (dec_false fact687) (dec_true fact688) (dec_false fact689) (dec_false
    fact690) (dec_true fact691) (dec_false fact692) (dec_false fact693) (dec_false fact694)
    (dec_false fact695) (dec_true fact696) (dec_false fact697) (dec_false fact698) (dec_false
    fact699) (dec_false fact700) (dec_false fact701) (dec_false fact702) (dec_false fact703)
    (dec_false fact704) (dec_false fact705) (dec_false fact706) (dec_false fact707)

/-- Existence of the indicated topological profile. -/
theorem existsRow245 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (271407
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises245⟩
-- 000000000011010000100000000000: product(product(gao-space, khalimsky-line), indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness246 : (¬(T0Space (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (¬(T1Space
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))))
    ∧ (¬(T2Space (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T25Space (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (¬(RegularSpace
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))))
    ∧ (¬(CompletelyRegularSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))))
    ∧ (¬(CompletelyNormalSpace (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine))
    × (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))
    ∧ (TopologyByExample.PathPreconnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))
    ∧ (¬(LocallyPathConnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))))
    ∧ (¬(TotallySeparatedSpace (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine))
    × (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤))))
    ∧ (¬(ParacompactSpace (((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) ×
    (WithTopology Bool ⊤)))) := ⟨fact710, fact711, fact712, fact713, fact714, fact716, fact718,
    fact720, fact722, fact724, fact726, fact728, fact734, fact736, fact738, fact739, fact741,
    fact742, fact744, fact745, fact746, fact747, fact749, fact750, fact732, fact751, fact752,
    fact754, fact756, fact758⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises246 : Core.studyRow (((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)) = (fun i ↦ (273408 : Nat).testBit
    i.val) :=
  Core.mk_realises 273408 (dec_false fact710) (dec_false fact711) (dec_false fact712) (dec_false
    fact713) (dec_false fact714) (dec_false fact716) (dec_false fact718) (dec_false fact720)
    (dec_false fact722) (dec_false fact724) (dec_true fact726) (dec_true fact728) (dec_false
    fact734) (dec_true fact736) (dec_false fact738) (dec_false fact739) (dec_false fact741)
    (dec_false fact742) (dec_true fact744) (dec_false fact745) (dec_false fact746) (dec_false
    fact747) (dec_false fact749) (dec_false fact750) (dec_false fact732) (dec_false fact751)
    (dec_false fact752) (dec_false fact754) (dec_false fact756) (dec_false fact758)

/-- Existence of the indicated topological profile. -/
theorem existsRow246 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273408
    : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)) × (WithTopology Bool ⊤)),
    inferInstance, realises246⟩
-- 100000000011010000100000000000: product(gao-space, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness247 : (T0Space ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))
    ∧ (¬(T1Space ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space)
    × (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Gao.Space)
    × (TopologyByExample.KhalimskyLine)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Gao.Space)
    × (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (LocallyConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)))) := ⟨fact759, fact760,
    fact761, fact762, fact763, fact715, fact717, fact719, fact721, fact723, fact725, fact727,
    fact764, fact735, fact737, fact765, fact766, fact767, fact743, fact768, fact769, fact770,
    fact748, fact771, fact731, fact772, fact773, fact753, fact755, fact757⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises247 : Core.studyRow ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.KhalimskyLine)) = (fun i ↦ (273409 : Nat).testBit i.val) :=
  Core.mk_realises 273409 (dec_true fact759) (dec_false fact760) (dec_false fact761) (dec_false
    fact762) (dec_false fact763) (dec_false fact715) (dec_false fact717) (dec_false fact719)
    (dec_false fact721) (dec_false fact723) (dec_true fact725) (dec_true fact727) (dec_false
    fact764) (dec_true fact735) (dec_false fact737) (dec_false fact765) (dec_false fact766)
    (dec_false fact767) (dec_true fact743) (dec_false fact768) (dec_false fact769) (dec_false
    fact770) (dec_false fact748) (dec_false fact771) (dec_false fact731) (dec_false fact772)
    (dec_false fact773) (dec_false fact753) (dec_false fact755) (dec_false fact757)

/-- Existence of the indicated topological profile. -/
theorem existsRow247 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (273409
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) × (TopologyByExample.KhalimskyLine)), inferInstance, realises247⟩
-- 000000000011110000100000000000: product(gao-space, interlocking-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness254 : (¬(T0Space ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T1Space ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T2Space ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T25Space ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(NormalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (PreconnectedSpace ((TopologyByExample.Gao.Space)
    × (TopologyByExample.InterlockingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)))) := ⟨fact775, fact776, fact777, fact778, fact779,
    fact780, fact781, fact782, fact783, fact784, fact785, fact786, fact787, fact788, fact789,
    fact790, fact791, fact792, fact793, fact794, fact795, fact796, fact797, fact798, fact799,
    fact800, fact801, fact802, fact803, fact804⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises254 : Core.studyRow ((TopologyByExample.Gao.Space) ×
    (TopologyByExample.InterlockingInterval)) = (fun i ↦ (277504 : Nat).testBit i.val) :=
  Core.mk_realises 277504 (dec_false fact775) (dec_false fact776) (dec_false fact777) (dec_false
    fact778) (dec_false fact779) (dec_false fact780) (dec_false fact781) (dec_false fact782)
    (dec_false fact783) (dec_false fact784) (dec_true fact785) (dec_true fact786) (dec_true
    fact787) (dec_true fact788) (dec_false fact789) (dec_false fact790) (dec_false fact791)
    (dec_false fact792) (dec_true fact793) (dec_false fact794) (dec_false fact795) (dec_false
    fact796) (dec_false fact797) (dec_false fact798) (dec_false fact799) (dec_false fact800)
    (dec_false fact801) (dec_false fact802) (dec_false fact803) (dec_false fact804)

/-- Existence of the indicated topological profile. -/
theorem existsRow254 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277504
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) × (TopologyByExample.InterlockingInterval)), inferInstance,
    realises254⟩
-- 000001000011110000100000000000: product( wedge( hewitt-condensed-bernstein-cone,
--   hewitt-condensed-rudin-arc), indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness259 : (¬(T0Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T2Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧ (RegularSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)))) := ⟨fact806, fact807, fact808, fact809, fact810, fact811, fact813,
    fact815, fact817, fact819, fact820, fact821, fact824, fact825, fact826, fact827, fact830,
    fact831, fact832, fact833, fact834, fact835, fact837, fact838, fact839, fact840, fact841,
    fact842, fact844, fact846⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises259 : Core.studyRow ((TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (277536 : Nat).testBit i.val) :=
  Core.mk_realises 277536 (dec_false fact806) (dec_false fact807) (dec_false fact808) (dec_false
    fact809) (dec_false fact810) (dec_true fact811) (dec_false fact813) (dec_false fact815)
    (dec_false fact817) (dec_false fact819) (dec_true fact820) (dec_true fact821) (dec_true
    fact824) (dec_true fact825) (dec_false fact826) (dec_false fact827) (dec_false fact830)
    (dec_false fact831) (dec_true fact832) (dec_false fact833) (dec_false fact834) (dec_false
    fact835) (dec_false fact837) (dec_false fact838) (dec_false fact839) (dec_false fact840)
    (dec_false fact841) (dec_false fact842) (dec_false fact844) (dec_false fact846)

/-- Existence of the indicated topological profile. -/
theorem existsRow259 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277536
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)) × (WithTopology Bool ⊤)), inferInstance,
    realises259⟩
-- 111101000011110000100000000000: wedge( hewitt-condensed-bernstein-cone,
--   hewitt-condensed-rudin-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness260 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))
    := ⟨fact847, fact848, fact849, fact850, fact851, Shared00.fact1091, fact812, fact814, fact816,
    fact818, Shared00.fact1080, Shared00.fact1089, fact822, Shared00.fact1086, Shared00.fact1087,
    fact852, Shared00.fact1079, Shared00.fact1083, Shared00.fact1092, fact823, fact853, fact854,
    fact836, fact855, fact828, fact856, fact857, Shared00.fact1082, fact843, fact845⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises260 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc)) =
    (fun i ↦ (277551 : Nat).testBit i.val) :=
  Core.mk_realises 277551 (dec_true fact847) (dec_true fact848) (dec_true fact849) (dec_true
    fact850) (dec_false fact851) (dec_true Shared00.fact1091) (dec_false fact812) (dec_false
    fact814) (dec_false fact816) (dec_false fact818) (dec_true Shared00.fact1080) (dec_true
    Shared00.fact1089) (dec_true fact822) (dec_true Shared00.fact1086) (dec_false
    Shared00.fact1087) (dec_false fact852) (dec_false Shared00.fact1079) (dec_false
    Shared00.fact1083) (dec_true Shared00.fact1092) (dec_false fact823) (dec_false fact853)
    (dec_false fact854) (dec_false fact836) (dec_false fact855) (dec_false fact828) (dec_false
    fact856) (dec_false fact857) (dec_false Shared00.fact1082) (dec_false fact843) (dec_false
    fact845)

/-- Existence of the indicated topological profile. -/
theorem existsRow260 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277551
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc)), inferInstance, realises260⟩
-- 000000010011110000100000000000: product(gao-space, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness261 : (¬(T0Space ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧
    (NormalSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧ (PreconnectedSpace
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ)
    ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ)
    ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Gao.Space) × (WithTopology (ℝ)
    ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Gao.Space) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Gao.Space) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)))) := ⟨fact858, fact859, fact860,
    fact861, fact862, fact863, fact864, fact865, fact211, fact866, fact867, fact868, fact224,
    fact229, fact233, fact869, fact870, fact871, fact872, fact225, fact873, fact874, fact875,
    fact876, fact877, fact878, fact879, fact880, fact881, fact882⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises261 : Core.studyRow ((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)) = (fun
    i ↦ (277632 : Nat).testBit i.val) :=
  Core.mk_realises 277632 (dec_false fact858) (dec_false fact859) (dec_false fact860) (dec_false
    fact861) (dec_false fact862) (dec_false fact863) (dec_false fact864) (dec_true fact865)
    (dec_false fact211) (dec_false fact866) (dec_true fact867) (dec_true fact868) (dec_true
    fact224) (dec_true fact229) (dec_false fact233) (dec_false fact869) (dec_false fact870)
    (dec_false fact871) (dec_true fact872) (dec_false fact225) (dec_false fact873) (dec_false
    fact874) (dec_false fact875) (dec_false fact876) (dec_false fact877) (dec_false fact878)
    (dec_false fact879) (dec_false fact880) (dec_false fact881) (dec_false fact882)

/-- Existence of the indicated topological profile. -/
theorem existsRow261 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277632
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) × (WithTopology (ℝ) ⊤)), inferInstance, realises261⟩
-- 100000010011110000100000000000: product(gao-space, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness262 : (T0Space ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((TopologyByExample.Gao.Space) × (Topology.WithUpper
    ℝ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧
    (PreconnectedSpace ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Gao.Space) × (Topology.WithUpper
    ℝ))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ))) ∧ (LocallyConnectedSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Gao.Space) × (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Gao.Space)
    × (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Gao.Space)
    × (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Gao.Space) ×
    (Topology.WithUpper ℝ)))) := ⟨fact883, fact885, fact886, fact887, fact888, fact889, fact890,
    fact892, fact893, fact894, fact895, fact896, fact897, fact898, fact899, fact900, fact901,
    fact902, fact903, fact904, fact905, fact906, fact907, fact908, fact909, fact910, fact911,
    fact912, fact913, fact914⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises262 : Core.studyRow ((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)) =
    (fun i ↦ (277633 : Nat).testBit i.val) :=
  Core.mk_realises 277633 (dec_true fact883) (dec_false fact885) (dec_false fact886) (dec_false
    fact887) (dec_false fact888) (dec_false fact889) (dec_false fact890) (dec_true fact892)
    (dec_false fact893) (dec_false fact894) (dec_true fact895) (dec_true fact896) (dec_true
    fact897) (dec_true fact898) (dec_false fact899) (dec_false fact900) (dec_false fact901)
    (dec_false fact902) (dec_true fact903) (dec_false fact904) (dec_false fact905) (dec_false
    fact906) (dec_false fact907) (dec_false fact908) (dec_false fact909) (dec_false fact910)
    (dec_false fact911) (dec_false fact912) (dec_false fact913) (dec_false fact914)

/-- Existence of the indicated topological profile. -/
theorem existsRow262 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (277633
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Gao.Space) × (Topology.WithUpper ℝ)), inferInstance, realises262⟩
-- 100000000011011000100000000000: closed-extension(half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness266 : (T0Space (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)))) := ⟨fact915, fact916,
    fact917, fact918, fact919, fact920, fact921, fact926, fact929, fact930, fact932, fact931,
    fact933, fact935, fact934, fact936, fact937, fact938, fact923, fact939, fact940, fact941,
    fact942, fact943, fact946, fact947, fact948, fact952, fact953, fact955⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises266 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.HalfDisc)) = (fun i ↦ (289793 : Nat).testBit i.val) :=
  Core.mk_realises 289793 (dec_true fact915) (dec_false fact916) (dec_false fact917) (dec_false
    fact918) (dec_false fact919) (dec_false fact920) (dec_false fact921) (dec_false fact926)
    (dec_false fact929) (dec_false fact930) (dec_true fact932) (dec_true fact931) (dec_false
    fact933) (dec_true fact935) (dec_true fact934) (dec_false fact936) (dec_false fact937)
    (dec_false fact938) (dec_true fact923) (dec_false fact939) (dec_false fact940) (dec_false
    fact941) (dec_false fact942) (dec_false fact943) (dec_false fact946) (dec_false fact947)
    (dec_false fact948) (dec_false fact952) (dec_false fact953) (dec_false fact955)

/-- Existence of the indicated topological profile. -/
theorem existsRow266 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (289793
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.HalfDisc)), inferInstance, realises266⟩
-- 110000000011111000100000000000: wedge(hewitt-condensed-rudin-arc, hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness275 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)))) := ⟨fact956, fact957, fact958, fact959, fact960,
    fact961, fact962, fact963, fact964, fact965, fact966, fact967, fact968, fact969, fact970,
    fact971, fact973, fact974, fact975, fact976, fact977, fact978, fact979, fact980, fact981,
    fact982, fact983, fact984, fact985, fact986⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises275 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarDoubledCircle)) = (fun
    i ↦ (293891 : Nat).testBit i.val) :=
  Core.mk_realises 293891 (dec_true fact956) (dec_true fact957) (dec_false fact958) (dec_false
    fact959) (dec_false fact960) (dec_false fact961) (dec_false fact962) (dec_false fact963)
    (dec_false fact964) (dec_false fact965) (dec_true fact966) (dec_true fact967) (dec_true
    fact968) (dec_true fact969) (dec_true fact970) (dec_false fact971) (dec_false fact973)
    (dec_false fact974) (dec_true fact975) (dec_false fact976) (dec_false fact977) (dec_false
    fact978) (dec_false fact979) (dec_false fact980) (dec_false fact981) (dec_false fact982)
    (dec_false fact983) (dec_false fact984) (dec_false fact985) (dec_false fact986)

/-- Existence of the indicated topological profile. -/
theorem existsRow275 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (293891
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittStarDoubledCircle)), inferInstance, realises275⟩
-- 000001000011111100100000000000: product(hewitt-condensed-rudin-arc, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness289 : (¬(T0Space ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology
    Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology
    Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedRudinArc)
    × (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool
    ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittCondensedRudinArc) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)))) := ⟨fact987, fact988,
    fact989, fact990, fact991, fact992, fact993, fact994, fact995, fact996, fact997, fact998,
    fact999, fact1000, fact1001, fact1002, fact1003, fact1004, fact1005, fact1006, fact1007,
    fact1008, fact1009, fact1010, fact1011, fact1012, fact1013, fact1014, fact1015, fact1016⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises289 : Core.studyRow ((TopologyByExample.HewittCondensedRudinArc) × (WithTopology
    Bool ⊤)) = (fun i ↦ (326688 : Nat).testBit i.val) :=
  Core.mk_realises 326688 (dec_false fact987) (dec_false fact988) (dec_false fact989) (dec_false
    fact990) (dec_false fact991) (dec_true fact992) (dec_false fact993) (dec_false fact994)
    (dec_false fact995) (dec_false fact996) (dec_true fact997) (dec_true fact998) (dec_true
    fact999) (dec_true fact1000) (dec_true fact1001) (dec_true fact1002) (dec_false fact1003)
    (dec_false fact1004) (dec_true fact1005) (dec_false fact1006) (dec_false fact1007) (dec_false
    fact1008) (dec_false fact1009) (dec_false fact1010) (dec_false fact1011) (dec_false fact1012)
    (dec_false fact1013) (dec_false fact1014) (dec_false fact1015) (dec_false fact1016)

/-- Existence of the indicated topological profile. -/
theorem existsRow289 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326688
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedRudinArc) × (WithTopology Bool ⊤)), inferInstance,
    realises289⟩
-- 111101000011111100100000000000: hewitt-condensed-rudin-arc

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness290 : (T0Space TopologyByExample.HewittCondensedRudinArc) ∧ (T1Space
    TopologyByExample.HewittCondensedRudinArc) ∧ (T2Space
    TopologyByExample.HewittCondensedRudinArc) ∧ (T25Space
    TopologyByExample.HewittCondensedRudinArc) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (RegularSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(NormalSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (PreconnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (LocallyPathConnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittCondensedRudinArc)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittCondensedRudinArc) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(CompactSpace
    TopologyByExample.HewittCondensedRudinArc)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittCondensedRudinArc)) := ⟨Shared03.fact248, Shared03.fact230,
    Shared03.fact226, Shared03.fact262, Shared03.fact249, Shared03.fact257, Shared03.fact250,
    Shared03.fact246, Shared03.fact247, Shared03.fact240, Shared03.fact225, Shared03.fact256,
    Shared03.fact229, Shared03.fact231, Shared03.fact227, Shared03.fact228, Shared03.fact234,
    Shared03.fact254, Shared03.fact224, Shared03.fact260, Shared03.fact258, Shared03.fact261,
    Shared03.fact263, Shared03.fact259, Shared03.fact251, Shared03.fact241, Shared03.fact242,
    Shared03.fact235, Shared03.fact238, Shared03.fact255⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises290 : Core.studyRow (TopologyByExample.HewittCondensedRudinArc) = (fun i ↦ (326703
    : Nat).testBit i.val) :=
  Core.mk_realises 326703 (dec_true Shared03.fact248) (dec_true Shared03.fact230) (dec_true
    Shared03.fact226) (dec_true Shared03.fact262) (dec_false Shared03.fact249) (dec_true
    Shared03.fact257) (dec_false Shared03.fact250) (dec_false Shared03.fact246) (dec_false
    Shared03.fact247) (dec_false Shared03.fact240) (dec_true Shared03.fact225) (dec_true
    Shared03.fact256) (dec_true Shared03.fact229) (dec_true Shared03.fact231) (dec_true
    Shared03.fact227) (dec_true Shared03.fact228) (dec_false Shared03.fact234) (dec_false
    Shared03.fact254) (dec_true Shared03.fact224) (dec_false Shared03.fact260) (dec_false
    Shared03.fact258) (dec_false Shared03.fact261) (dec_false Shared03.fact263) (dec_false
    Shared03.fact259) (dec_false Shared03.fact251) (dec_false Shared03.fact241) (dec_false
    Shared03.fact242) (dec_false Shared03.fact235) (dec_false Shared03.fact238) (dec_false
    Shared03.fact255)

/-- Existence of the indicated topological profile. -/
theorem existsRow290 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (326703
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittCondensedRudinArc), inferInstance, realises290⟩
-- 111101000010010000010000000000: wedge(hewitt-bernstein-tpd, rudin-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness328 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)))) := ⟨fact1017, fact1018, fact1019, fact1020,
    fact1021, fact1022, fact1023, fact1024, fact1025, fact1026, fact1027, fact1028, fact1029,
    fact1030, fact1031, fact1032, fact1034, fact1035, fact1036, fact1037, fact1038, fact1039,
    fact1040, fact1041, fact1042, fact1043, fact1044, fact1045, fact1046, fact1047⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises328 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.RudinBernsteinSpace)) = (fun i
    ↦ (533551 : Nat).testBit i.val) :=
  Core.mk_realises 533551 (dec_true fact1017) (dec_true fact1018) (dec_true fact1019) (dec_true
    fact1020) (dec_false fact1021) (dec_true fact1022) (dec_false fact1023) (dec_false fact1024)
    (dec_false fact1025) (dec_false fact1026) (dec_true fact1027) (dec_false fact1028) (dec_false
    fact1029) (dec_true fact1030) (dec_false fact1031) (dec_false fact1032) (dec_false fact1034)
    (dec_false fact1035) (dec_false fact1036) (dec_true fact1037) (dec_false fact1038) (dec_false
    fact1039) (dec_false fact1040) (dec_false fact1041) (dec_false fact1042) (dec_false fact1043)
    (dec_false fact1044) (dec_false fact1045) (dec_false fact1046) (dec_false fact1047)

/-- Existence of the indicated topological profile. -/
theorem existsRow328 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (533551
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.RudinBernsteinSpace)), inferInstance, realises328⟩
-- 100000000000000000000000000100: sum(half-disc, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness426 : (T0Space ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom))) ∧
    (¬(T1Space ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)))) := ⟨fact1048, fact1049, fact1050, fact1051, fact1052,
    fact1053, fact1054, fact1055, fact1056, fact1057, fact1059, fact1060, fact1061, fact1062,
    fact1063, fact1064, fact1065, fact1066, fact1067, fact1068, fact1069, fact1070, fact1071,
    fact1072, fact1073, fact1074, fact1075, fact1076, fact1077, fact1078⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises426 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (134217729 : Nat).testBit i.val) :=
  Core.mk_realises 134217729 (dec_true fact1048) (dec_false fact1049) (dec_false fact1050)
    (dec_false fact1051) (dec_false fact1052) (dec_false fact1053) (dec_false fact1054) (dec_false
    fact1055) (dec_false fact1056) (dec_false fact1057) (dec_false fact1059) (dec_false fact1060)
    (dec_false fact1061) (dec_false fact1062) (dec_false fact1063) (dec_false fact1064) (dec_false
    fact1065) (dec_false fact1066) (dec_false fact1067) (dec_false fact1068) (dec_false fact1069)
    (dec_false fact1070) (dec_false fact1071) (dec_false fact1072) (dec_false fact1073) (dec_false
    fact1074) (dec_false fact1075) (dec_true fact1076) (dec_false fact1077) (dec_false fact1078)

/-- Existence of the indicated topological profile. -/
theorem existsRow426 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217729 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IntegerBroom)), inferInstance, realises426⟩
-- 111101000000000000000000000100: sum(hewitt-condensed-comb, hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness432 : (T0Space ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb))) ∧ (T1Space ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb))) ∧ (T2Space ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb))) ∧ (T25Space ((TopologyByExample.HewittCondensedComb)
    ⊕ (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (RegularSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(NormalSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)))) := ⟨fact1079, fact1080, fact1081, fact1082,
    fact1083, fact1084, fact1085, fact1086, fact1087, fact1088, fact1090, fact1091, fact1092,
    fact1093, fact1094, fact1095, fact1096, fact1098, fact1099, fact1097, fact1100, fact1101,
    fact1102, fact1103, fact1104, fact1105, fact1106, fact1107, fact1108, fact1109⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises432 : Core.studyRow ((TopologyByExample.HewittCondensedComb) ⊕
    (TopologyByExample.HewittCondensedComb)) = (fun i ↦ (134217775 : Nat).testBit i.val) :=
  Core.mk_realises 134217775 (dec_true fact1079) (dec_true fact1080) (dec_true fact1081) (dec_true
    fact1082) (dec_false fact1083) (dec_true fact1084) (dec_false fact1085) (dec_false fact1086)
    (dec_false fact1087) (dec_false fact1088) (dec_false fact1090) (dec_false fact1091) (dec_false
    fact1092) (dec_false fact1093) (dec_false fact1094) (dec_false fact1095) (dec_false fact1096)
    (dec_false fact1098) (dec_false fact1099) (dec_false fact1097) (dec_false fact1100) (dec_false
    fact1101) (dec_false fact1102) (dec_false fact1103) (dec_false fact1104) (dec_false fact1105)
    (dec_false fact1106) (dec_true fact1107) (dec_false fact1108) (dec_false fact1109)

/-- Existence of the indicated topological profile. -/
theorem existsRow432 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134217775 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedComb) ⊕ (TopologyByExample.HewittCondensedComb)),
    inferInstance, realises432⟩
-- 111101000010000000000000000100: wedge(warsaw-circle, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness453 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact1110, fact1111, fact1112, fact1113,
    fact1114, fact1115, fact1116, fact1117, fact1118, fact1119, fact1120, fact1121, fact1122,
    fact1123, fact1124, fact1125, fact1126, fact1127, fact1128, fact1129, fact1130, fact1131,
    fact1132, fact1133, fact1134, fact1135, fact1136, fact1137, fact1138, fact1139⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises453 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦
    (134218799 : Nat).testBit i.val) :=
  Core.mk_realises 134218799 (dec_true fact1110) (dec_true fact1111) (dec_true fact1112) (dec_true
    fact1113) (dec_false fact1114) (dec_true fact1115) (dec_false fact1116) (dec_false fact1117)
    (dec_false fact1118) (dec_false fact1119) (dec_true fact1120) (dec_false fact1121) (dec_false
    fact1122) (dec_false fact1123) (dec_false fact1124) (dec_false fact1125) (dec_false fact1126)
    (dec_false fact1127) (dec_false fact1128) (dec_false fact1129) (dec_false fact1130) (dec_false
    fact1131) (dec_false fact1132) (dec_false fact1133) (dec_false fact1134) (dec_false fact1135)
    (dec_false fact1136) (dec_true fact1137) (dec_false fact1138) (dec_false fact1139)

/-- Existence of the indicated topological profile. -/
theorem existsRow453 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218799 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance, realises453⟩
-- 100000000011000000000000000100: wedge(half-disc, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness468 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)))) := ⟨fact1140, fact1141,
    fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1148, fact1149, fact1150,
    fact1151, fact1152, fact1153, fact1154, fact1155, fact1157, fact1159, fact1156, fact1160,
    fact1161, fact1162, fact1163, fact1164, fact1165, fact1166, fact1167, fact1168, fact1169,
    fact1170⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises468 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.IntegerBroom)) = (fun i ↦ (134220801 :
    Nat).testBit i.val) :=
  Core.mk_realises 134220801 (dec_true fact1140) (dec_false fact1141) (dec_false fact1142)
    (dec_false fact1143) (dec_false fact1144) (dec_false fact1145) (dec_false fact1146) (dec_false
    fact1147) (dec_false fact1148) (dec_false fact1149) (dec_true fact1150) (dec_true fact1151)
    (dec_false fact1152) (dec_false fact1153) (dec_false fact1154) (dec_false fact1155) (dec_false
    fact1157) (dec_false fact1159) (dec_false fact1156) (dec_false fact1160) (dec_false fact1161)
    (dec_false fact1162) (dec_false fact1163) (dec_false fact1164) (dec_false fact1165) (dec_false
    fact1166) (dec_false fact1167) (dec_true fact1168) (dec_false fact1169) (dec_false fact1170)

/-- Existence of the indicated topological profile. -/
theorem existsRow468 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220801 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.IntegerBroom)), inferInstance, realises468⟩
-- 000001000011000000000000000100: indiscrete-tail-blowup(hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness470 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)))) :=
    ⟨fact1171, fact1172, fact1175, fact1176, fact1177, fact1178, fact1179, fact1180, fact1181,
    fact1182, fact1183, fact1173, fact1174, fact1184, fact1185, fact1186, fact1187, fact1188,
    fact1189, fact1190, fact1191, fact1192, fact1193, fact1194, fact1196, fact1197, fact1198,
    fact1199, fact1200, fact1201⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises470 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedComb)) = (fun i ↦ (134220832 : Nat).testBit i.val) :=
  Core.mk_realises 134220832 (dec_false fact1171) (dec_false fact1172) (dec_false fact1175)
    (dec_false fact1176) (dec_false fact1177) (dec_true fact1178) (dec_false fact1179) (dec_false
    fact1180) (dec_false fact1181) (dec_false fact1182) (dec_true fact1183) (dec_true fact1173)
    (dec_false fact1174) (dec_false fact1184) (dec_false fact1185) (dec_false fact1186) (dec_false
    fact1187) (dec_false fact1188) (dec_false fact1189) (dec_false fact1190) (dec_false fact1191)
    (dec_false fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false fact1196) (dec_false
    fact1197) (dec_false fact1198) (dec_true fact1199) (dec_false fact1200) (dec_false fact1201)

/-- Existence of the indicated topological profile. -/
theorem existsRow470 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220832 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedComb)), inferInstance,
    realises470⟩
-- 111101000011100000000000000100: uniform-cone(hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness486 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)))) := ⟨fact1202, fact1203, fact1204, fact1205,
    fact1206, fact1207, fact1208, fact1209, fact1210, fact1211, fact1213, fact1212, fact1214,
    fact1215, fact1216, fact1217, fact1218, fact1219, fact1220, fact1222, fact1225, fact1226,
    fact1227, fact1228, fact1224, fact1223, fact1229, fact1230, fact1231, fact1232⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises486 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedComb)) = (fun i ↦ (134224943 : Nat).testBit i.val) :=
  Core.mk_realises 134224943 (dec_true fact1202) (dec_true fact1203) (dec_true fact1204) (dec_true
    fact1205) (dec_false fact1206) (dec_true fact1207) (dec_false fact1208) (dec_false fact1209)
    (dec_false fact1210) (dec_false fact1211) (dec_true fact1213) (dec_true fact1212) (dec_true
    fact1214) (dec_false fact1215) (dec_false fact1216) (dec_false fact1217) (dec_false fact1218)
    (dec_false fact1219) (dec_false fact1220) (dec_false fact1222) (dec_false fact1225) (dec_false
    fact1226) (dec_false fact1227) (dec_false fact1228) (dec_false fact1224) (dec_false fact1223)
    (dec_false fact1229) (dec_true fact1230) (dec_false fact1231) (dec_false fact1232)

/-- Existence of the indicated topological profile. -/
theorem existsRow486 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134224943 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.HewittCondensedComb)), inferInstance,
    realises486⟩
-- 110000000000010000000000000100: sum(cofinite-naturals, half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness502 : (T0Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc))) ∧ (T1Space
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace ((CofiniteTopology ℕ)
    ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)))) ∧ (LocallyConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc))) ∧ (¬(LocallyPathConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ)
    ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.HalfDisc)))) := ⟨fact1233, fact1234, fact1235, fact1236, fact1237, fact1238,
    fact1239, fact1240, fact1241, fact1242, fact1244, fact1245, fact1246, fact1247, fact1248,
    fact1249, fact1250, fact1252, fact1253, fact1251, fact1254, fact1255, fact1256, fact1257,
    fact1258, fact1259, fact1260, fact1261, fact1262, fact1263⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises502 : Core.studyRow ((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)) = (fun i
    ↦ (134225923 : Nat).testBit i.val) :=
  Core.mk_realises 134225923 (dec_true fact1233) (dec_true fact1234) (dec_false fact1235)
    (dec_false fact1236) (dec_false fact1237) (dec_false fact1238) (dec_false fact1239) (dec_false
    fact1240) (dec_false fact1241) (dec_false fact1242) (dec_false fact1244) (dec_false fact1245)
    (dec_false fact1246) (dec_true fact1247) (dec_false fact1248) (dec_false fact1249) (dec_false
    fact1250) (dec_false fact1252) (dec_false fact1253) (dec_false fact1251) (dec_false fact1254)
    (dec_false fact1255) (dec_false fact1256) (dec_false fact1257) (dec_false fact1258) (dec_false
    fact1259) (dec_false fact1260) (dec_true fact1261) (dec_false fact1262) (dec_false fact1263)

/-- Existence of the indicated topological profile. -/
theorem existsRow502 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225923 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (TopologyByExample.HalfDisc)), inferInstance, realises502⟩
-- 111100000000010000000000000100: sum(half-disc, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness504 : (T0Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact1264, fact1265, fact1266, fact1267,
    fact1268, fact1269, fact1270, fact1271, fact1272, fact1273, fact1274, fact1275, fact1276,
    fact1277, fact1278, fact1279, fact1280, fact1282, fact1283, fact1281, fact1284, fact1285,
    fact1286, fact1287, fact1288, fact1289, fact1290, fact1291, fact1292, fact1293⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises504 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134225935 : Nat).testBit i.val) :=
  Core.mk_realises 134225935 (dec_true fact1264) (dec_true fact1265) (dec_true fact1266) (dec_true
    fact1267) (dec_false fact1268) (dec_false fact1269) (dec_false fact1270) (dec_false fact1271)
    (dec_false fact1272) (dec_false fact1273) (dec_false fact1274) (dec_false fact1275) (dec_false
    fact1276) (dec_true fact1277) (dec_false fact1278) (dec_false fact1279) (dec_false fact1280)
    (dec_false fact1282) (dec_false fact1283) (dec_false fact1281) (dec_false fact1284) (dec_false
    fact1285) (dec_false fact1286) (dec_false fact1287) (dec_false fact1288) (dec_false fact1289)
    (dec_false fact1290) (dec_true fact1291) (dec_false fact1292) (dec_false fact1293)

/-- Existence of the indicated topological profile. -/
theorem existsRow504 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225935 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance,
    realises504⟩
-- 111110000000010000000000000100: sum(half-disc, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness505 : (T0Space ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T1Space ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T2Space ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T25Space ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(RegularSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact1294, fact1295, fact1296, fact1297,
    fact1298, fact1299, fact1300, fact1301, fact1302, fact1303, fact1305, fact1306, fact1307,
    fact1308, fact1309, fact1310, fact1311, fact1313, fact1314, fact1312, fact1315, fact1316,
    fact1317, fact1318, fact1319, fact1320, fact1321, fact1322, fact1323, fact1324⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises505 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (134225951 : Nat).testBit i.val) :=
  Core.mk_realises 134225951 (dec_true fact1294) (dec_true fact1295) (dec_true fact1296) (dec_true
    fact1297) (dec_true fact1298) (dec_false fact1299) (dec_false fact1300) (dec_false fact1301)
    (dec_false fact1302) (dec_false fact1303) (dec_false fact1305) (dec_false fact1306) (dec_false
    fact1307) (dec_true fact1308) (dec_false fact1309) (dec_false fact1310) (dec_false fact1311)
    (dec_false fact1313) (dec_false fact1314) (dec_false fact1312) (dec_false fact1315) (dec_false
    fact1316) (dec_false fact1317) (dec_false fact1318) (dec_false fact1319) (dec_false fact1320)
    (dec_false fact1321) (dec_true fact1322) (dec_false fact1323) (dec_false fact1324)

/-- Existence of the indicated topological profile. -/
theorem existsRow505 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225951 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (OnePoint TopologyByExample.OpenLongRay)), inferInstance,
    realises505⟩
-- 000001000000010000000000000100: sum(indiscrete-pair, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness506 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PreconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))
    ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact1325,
    fact1326, fact1327, fact1328, fact1329, fact1330, fact1331, fact1332, fact1333, fact1334,
    fact1335, fact1336, fact1337, fact1338, fact1339, fact1340, fact1341, fact1342, fact1343,
    fact1344, fact1345, fact1346, fact1347, fact1348, fact1349, fact1350, fact1351, fact1352,
    fact1353, fact1354⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises506 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134225952 : Nat).testBit i.val) :=
  Core.mk_realises 134225952 (dec_false fact1325) (dec_false fact1326) (dec_false fact1327)
    (dec_false fact1328) (dec_false fact1329) (dec_true fact1330) (dec_false fact1331) (dec_false
    fact1332) (dec_false fact1333) (dec_false fact1334) (dec_false fact1335) (dec_false fact1336)
    (dec_false fact1337) (dec_true fact1338) (dec_false fact1339) (dec_false fact1340) (dec_false
    fact1341) (dec_false fact1342) (dec_false fact1343) (dec_false fact1344) (dec_false fact1345)
    (dec_false fact1346) (dec_false fact1347) (dec_false fact1348) (dec_false fact1349) (dec_false
    fact1350) (dec_false fact1351) (dec_true fact1352) (dec_false fact1353) (dec_false fact1354)

/-- Existence of the indicated topological profile. -/
theorem existsRow506 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225952 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance,
    realises506⟩
-- 111101000000010000000000000100: sum( hewitt-condensed-bernstein-cone,
--   hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness507 : (T0Space ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T1Space
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T2Space
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T25Space
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (RegularSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone)
    ⊕ (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittCondensedBernsteinCone)
    ⊕ (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact1355, fact1356, fact1357, fact1358,
    fact1359, fact1360, fact1361, fact1362, fact1363, fact1364, fact1366, fact1367, fact1368,
    fact1369, fact1370, fact1371, fact1372, fact1374, fact1375, fact1373, fact1376, fact1377,
    fact1378, fact1379, fact1380, fact1381, fact1382, fact1383, fact1384, fact1385⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises507 : Core.studyRow ((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦ (134225967 : Nat).testBit i.val)
    :=
  Core.mk_realises 134225967 (dec_true fact1355) (dec_true fact1356) (dec_true fact1357) (dec_true
    fact1358) (dec_false fact1359) (dec_true fact1360) (dec_false fact1361) (dec_false fact1362)
    (dec_false fact1363) (dec_false fact1364) (dec_false fact1366) (dec_false fact1367) (dec_false
    fact1368) (dec_true fact1369) (dec_false fact1370) (dec_false fact1371) (dec_false fact1372)
    (dec_false fact1374) (dec_false fact1375) (dec_false fact1373) (dec_false fact1376) (dec_false
    fact1377) (dec_false fact1378) (dec_false fact1379) (dec_false fact1380) (dec_false fact1381)
    (dec_false fact1382) (dec_true fact1383) (dec_false fact1384) (dec_false fact1385)

/-- Existence of the indicated topological profile. -/
theorem existsRow507 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225967 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedBernsteinCone) ⊕
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises507⟩
-- 110000000010010000000000000100: wedge(cofinite-naturals, half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness523 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc))) ∧ (T1Space (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.HalfDisc))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)))) := ⟨fact1386, fact1387, fact1388, fact1389, fact1390, fact1391,
    fact1392, fact1393, fact1394, fact1395, fact1396, fact1397, fact1398, fact1399, fact1400,
    fact1401, fact1403, fact1404, fact1405, fact1402, fact1406, fact1407, fact1408, fact1409,
    fact1410, fact1411, fact1412, fact1413, fact1414, fact1415⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises523 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HalfDisc)) = (fun i ↦ (134226947 : Nat).testBit i.val) :=
  Core.mk_realises 134226947 (dec_true fact1386) (dec_true fact1387) (dec_false fact1388)
    (dec_false fact1389) (dec_false fact1390) (dec_false fact1391) (dec_false fact1392) (dec_false
    fact1393) (dec_false fact1394) (dec_false fact1395) (dec_true fact1396) (dec_false fact1397)
    (dec_false fact1398) (dec_true fact1399) (dec_false fact1400) (dec_false fact1401) (dec_false
    fact1403) (dec_false fact1404) (dec_false fact1405) (dec_false fact1402) (dec_false fact1406)
    (dec_false fact1407) (dec_false fact1408) (dec_false fact1409) (dec_false fact1410) (dec_false
    fact1411) (dec_false fact1412) (dec_true fact1413) (dec_false fact1414) (dec_false fact1415)

/-- Existence of the indicated topological profile. -/
theorem existsRow523 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226947 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.HalfDisc)),
    inferInstance, realises523⟩
-- 111100000010010000000000000100: wedge(half-disc, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness525 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact1416, fact1417, fact1418, fact1419,
    fact1420, fact1421, fact1422, fact1423, fact1424, fact1425, fact1426, fact1427, fact1428,
    fact1429, fact1430, fact1431, fact1432, fact1433, fact1434, fact1435, fact1436, fact1437,
    fact1438, fact1439, fact1440, fact1441, fact1442, fact1443, fact1444, fact1445⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises525 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦
    (134226959 : Nat).testBit i.val) :=
  Core.mk_realises 134226959 (dec_true fact1416) (dec_true fact1417) (dec_true fact1418) (dec_true
    fact1419) (dec_false fact1420) (dec_false fact1421) (dec_false fact1422) (dec_false fact1423)
    (dec_false fact1424) (dec_false fact1425) (dec_true fact1426) (dec_false fact1427) (dec_false
    fact1428) (dec_true fact1429) (dec_false fact1430) (dec_false fact1431) (dec_false fact1432)
    (dec_false fact1433) (dec_false fact1434) (dec_false fact1435) (dec_false fact1436) (dec_false
    fact1437) (dec_false fact1438) (dec_false fact1439) (dec_false fact1440) (dec_false fact1441)
    (dec_false fact1442) (dec_true fact1443) (dec_false fact1444) (dec_false fact1445)

/-- Existence of the indicated topological profile. -/
theorem existsRow525 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226959 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance, realises525⟩
-- 111110000010010000000000000100: wedge(closed-long-ray, half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness526 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.HalfDisc))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.HalfDisc)))) := ⟨fact1446, fact1447,
    fact1448, fact1449, fact1450, fact1451, fact1452, fact1453, fact1454, fact1455, fact1456,
    fact1457, fact1458, fact1459, fact1460, fact1461, fact1463, fact1464, fact1465, fact1466,
    fact1467, fact1468, fact1469, fact1470, fact1471, fact1472, fact1473, fact1474, fact1475,
    fact1476⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises526 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.HalfDisc)) = (fun i ↦ (134226975 : Nat).testBit
    i.val) :=
  Core.mk_realises 134226975 (dec_true fact1446) (dec_true fact1447) (dec_true fact1448) (dec_true
    fact1449) (dec_true fact1450) (dec_false fact1451) (dec_false fact1452) (dec_false fact1453)
    (dec_false fact1454) (dec_false fact1455) (dec_true fact1456) (dec_false fact1457) (dec_false
    fact1458) (dec_true fact1459) (dec_false fact1460) (dec_false fact1461) (dec_false fact1463)
    (dec_false fact1464) (dec_false fact1465) (dec_false fact1466) (dec_false fact1467) (dec_false
    fact1468) (dec_false fact1469) (dec_false fact1470) (dec_false fact1471) (dec_false fact1472)
    (dec_false fact1473) (dec_true fact1474) (dec_false fact1475) (dec_false fact1476)

/-- Existence of the indicated topological profile. -/
theorem existsRow526 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226975 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.HalfDisc)), inferInstance, realises526⟩
-- 000001000010010000000000000100: indiscrete-loop-blowup(hewitt-bernstein-tpd)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05
