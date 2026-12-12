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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard00.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(DiscreteTopology (sp67)) :=
  propLogic0 _ _ fact1051 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp67)) :=
  propLogic10 _ _ _ fact1050 fact1052 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic97 _ _ _ fact1053 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TotallyDisconnectedSpace (sp67)) :=
  propLogic9 _ _ _ fact1000 fact1052 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic97 _ _ _ fact1055 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TotallySeparatedSpace (sp67)) :=
  propLogic1 _ _ fact1007 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic97 _ _ _ fact1057 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : LocallyConnectedSpace (sp67) :=
  propLogic3 _ _ fact1050 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(ZeroDimensionalSpace (sp67)) :=
  propLogic9 _ _ _ fact1059 fact1018 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic97 _ _ _ fact1060 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(DiscreteTopology (sp34)) :=
  propLogic100 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

private theorem fact1065 : ¬ IsMeagre (Set.univ : Set (sp67)) :=
  propLogic4 _ _ fact1001 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (sp67)))

private theorem fact1066 : ¬(CountablyCompactSpace TopologyByExample.Appert) :=
  propLogic7 _ _ _ Shared02.fact29 Shared02.fact9 (fun _ _ ↦
    «conditional_rule.lindelof-countably-compact-implies-compact» (X :=
    (TopologyByExample.Appert)))

private theorem fact1067 : ¬(CountablyCompactSpace (sp67)) :=
  propLogic13 _ _ fact1066 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(TopologyByExample.CountablyMetacompactSpace (sp67)) :=
  propLogic75 _ _ _ _ fact1065 fact1006 fact1067 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (sp67)) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(TopologyByExample.CountablyMetacompactSpace (sp34)) :=
  propLogic97 _ _ _ fact1068 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(CompactSpace (sp34)) :=
  propLogic100 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(ParacompactSpace (sp34)) :=
  propLogic97 _ _ _ fact1018 («conditional_rule.sum-paracompact» (X := (TopologyByExample.Appert))
    (Y := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(TopologyByExample.ArcConnectedSpace (sp67)) :=
  propLogic8 _ _ _ fact1015 fact1003 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp67)) :=
  propLogic39 _ _ _ fact1015 fact1052 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : TopologyByExample.BiconnectedSpace (sp67) :=
  propLogic3 _ _ fact1016 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp67)))

private theorem fact1075 : ¬(FirstCountableTopology (sp67)) :=
  propLogic13 _ _ Shared02.fact12 («conditional_rule.closed-extension-first-countable» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(TopologicalSpace.MetrizableSpace (sp67)) :=
  propLogic1 _ _ fact1075 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp67)) :=
  propLogic0 _ _ fact1076 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp67)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : T0Space (sp61) :=
  propLogic137 _ _ _ Shared02.fact637 Shared02.fact82 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : T1Space (sp61) :=
  propLogic137 _ _ _ Shared02.fact645 Shared02.fact88 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : T2Space (sp61) :=
  propLogic137 _ _ _ Shared02.fact630 Shared02.fact87 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : T25Space (sp61) :=
  propLogic137 _ _ _ Shared02.fact649 Shared02.fact92 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : TopologyByExample.FunctionallyHausdorffSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact638 Shared02.fact83
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : RegularSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact644 Shared02.fact86 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : CompletelyRegularSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact625 Shared02.fact78 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(NormalSpace (sp61)) :=
  propLogic68 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic68 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic93 _ _ _ Shared02.fact85 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

private theorem condition1088 : Nonempty TopologyByExample.MADPsiSpace := by
  have h2346 : Nonempty TopologyByExample.MADPsiSpace := inferInstance
  exact h2346

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(PreconnectedSpace (sp61)) :=
  have _h2347 : Nonempty TopologyByExample.MADPsiSpace := condition1088
  have _h2348 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h2351 : Nonempty TopologyByExample.MADPsiSpace := condition1088
  have _h2352 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.MADPsiSpace))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact1090 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(LocallyConnectedSpace (sp61)) :=
  propLogic93 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic93 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic93 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic0 _ _ fact1089 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact1095 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  have _h2367 : Nonempty TopologyByExample.MADPsiSpace := condition1088
  have _h2368 : Nonempty TopologyByExample.Balogh.Space := condition13
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : TopologyByExample.TotallyPathDisconnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact647 Shared02.fact90
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : TotallyDisconnectedSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact646 Shared02.fact89 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : TotallySeparatedSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact648 Shared02.fact91 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ZeroDimensionalSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact624 Shared02.fact77 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : TopologyByExample.ScatteredSpace (sp61) :=
  propLogic137 _ _ _ Shared02.fact636 Shared02.fact81 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(DiscreteTopology (sp61)) :=
  propLogic93 _ _ _ fact22 («conditional_rule.sum-discrete» (X := (TopologyByExample.MADPsiSpace))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic93 _ _ _ fact35 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic93 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(TopologyByExample.CountablyMetacompactSpace (sp61)) :=
  propLogic93 _ _ _ Shared02.fact79 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(CompactSpace (sp61)) :=
  propLogic93 _ _ _ fact42 («conditional_rule.sum-compact» (X := (TopologyByExample.MADPsiSpace))
    (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(ParacompactSpace (sp61)) :=
  propLogic93 _ _ _ fact44 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(DiscreteTopology (sp44)) :=
  propLogic97 _ _ _ fact22 («conditional_rule.sum-discrete» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(PreconnectedSpace (sp44)) :=
  propLogic38 _ _ _ Shared02.fact1170 fact1109 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(IndiscreteTopology TopologyByExample.Balogh.Space) :=
  propLogic0 _ _ Shared02.fact85 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.Balogh.Space) :=
  propLogic48 _ _ _ Shared02.fact78 fact1111 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  propLogic170 _ _ _ fact1112 («conditional_rule.sum-strongly-connected-summands» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  propLogic8 _ _ _ Shared02.fact1166 fact1113 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact1114 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact23 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic8 _ _ _ Shared02.fact1166 fact1113 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1119 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ZeroDimensionalSpace (sp44) :=
  propLogic138 _ _ _ Shared02.fact737 Shared02.fact77 («conditional_rule.sum-zero-dimensional» (X
    := (OnePoint (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic97 _ _ _ fact35 («conditional_rule.sum-metrizable» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic97 _ _ _ fact37 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(CompactSpace (sp44)) :=
  propLogic97 _ _ _ fact42 («conditional_rule.sum-compact» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(ParacompactSpace (sp44)) :=
  propLogic97 _ _ _ fact44 («conditional_rule.sum-paracompact» (X := (OnePoint
    (TopologyByExample.MADPsiSpace))) (Y := (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(PreconnectedSpace TopologyByExample.Balogh.Space) :=
  propLogic38 _ _ _ Shared02.fact89 fact22 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ fact1126 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.Balogh.Space)))

private theorem fact1128 : ¬(Subsingleton TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ fact22 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Balogh.Space) :=
  propLogic8 _ _ _ Shared02.fact81 fact1128 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Balogh.Space) :=
  propLogic0 _ _ fact1126 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Balogh.Space) :=
  propLogic1 _ _ fact1130 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Balogh.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : T0Space (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact261 («conditional_rule.countable-power-t0» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : T0Space (sp76) :=
  propLogic138 _ _ _ Shared00.fact133 fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : T1Space (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact274 («conditional_rule.countable-power-t1» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : T1Space (sp76) :=
  propLogic138 _ _ _ Shared03.fact411 fact1134 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : T2Space (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact273 («conditional_rule.countable-power-t2» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : T2Space (sp76) :=
  propLogic138 _ _ _ Shared03.fact410 fact1136 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : T25Space (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact279 («conditional_rule.countable-power-urysohn» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : T25Space (sp76) :=
  propLogic138 _ _ _ Shared00.fact682 fact1138 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : TopologyByExample.FunctionallyHausdorffSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact262 («conditional_rule.countable-power-functionally-hausdorff» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : TopologyByExample.FunctionallyHausdorffSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact673 fact1140 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : RegularSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared03.fact703 («conditional_rule.countable-power-regular» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : RegularSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact921 fact1142 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : CompletelyRegularSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared03.fact679 («conditional_rule.countable-power-completely-regular» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : CompletelyRegularSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact922 fact1144 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : TopologicalSpace.MetrizableSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared03.fact698 («conditional_rule.countable-power-metrizable» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ParacompactSpace (ℕ → ℕ) :=
  propLogic4 _ _ fact1146 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : NormalSpace (ℕ → ℕ) :=
  propLogic5 _ _ _ fact1147 fact1136 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : NormalSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact469 fact1148 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : PerfectlyNormalSpace (ℕ → ℕ) :=
  propLogic4 _ _ fact1146 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X := (ℕ
    → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : CompletelyNormalSpace (ℕ → ℕ) :=
  propLogic3 _ _ fact1150 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : CompletelyNormalSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact430 fact1151 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(PerfectlyNormalSpace (sp76)) :=
  propLogic100 _ _ _ Shared02.fact905 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

private theorem condition1154 : Nonempty TopologyByExample.LongLine := by
  have h2483 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h2483

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1155 : Nonempty (ℕ → ℕ) := by
  have h2485 : Nonempty (ℕ → ℕ) := inferInstance
  exact h2485

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(PreconnectedSpace (sp76)) :=
  have _h2484 : Nonempty TopologyByExample.LongLine := condition1154
  have _h2486 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.LongLine)) (Y := (ℕ
    → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TopologyByExample.PathPreconnectedSpace (sp76)) :=
  have _h2489 : Nonempty TopologyByExample.LongLine := condition1154
  have _h2490 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.LongLine)) (Y
    := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(TopologyByExample.ArcConnectedSpace (sp76)) :=
  propLogic0 _ _ fact1157 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(LocallyConnectedSpace (ℕ → ℕ)) :=
  propLogic20 _ _ _ Shared03.fact684 («conditional_rule.countable-power-locally-connected» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(LocallyConnectedSpace (sp76)) :=
  propLogic97 _ _ _ fact1159 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(LocallyPathConnectedSpace (ℕ → ℕ)) :=
  propLogic19 _ _ _ Shared03.fact701 («conditional_rule.countable-power-locally-path-connected» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(LocallyPathConnectedSpace (sp76)) :=
  propLogic97 _ _ _ fact1161 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.LocallyArcConnectedSpace (ℕ → ℕ)) :=
  propLogic0 _ _ fact1161 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp76)) :=
  propLogic97 _ _ _ fact1163 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic0 _ _ fact1156 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared02.fact908 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic12 _ _ _ fact1135 fact1166 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  have _h2513 : Nonempty TopologyByExample.LongLine := condition1154
  have _h2514 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.LongLine))
    (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact678 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact680 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(ZeroDimensionalSpace (sp76)) :=
  propLogic100 _ _ _ Shared02.fact968 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(TopologyByExample.ScatteredSpace (ℕ → ℕ)) :=
  propLogic16 _ _ Shared03.fact683 («conditional_rule.countable-power-scattered» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic97 _ _ _ fact1172 («conditional_rule.sum-scattered» (X := (TopologyByExample.LongLine))
    (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(DiscreteTopology (ℕ → ℕ)) :=
  propLogic16 _ _ Shared03.fact683 («conditional_rule.countable-power-discrete» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(DiscreteTopology (sp76)) :=
  propLogic97 _ _ _ fact1174 («conditional_rule.sum-discrete» (X := (TopologyByExample.LongLine))
    (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  propLogic100 _ _ _ Shared02.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact671 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

private theorem fact1178 : TopologyByExample.CountablyParacompactSpace (ℕ → ℕ) :=
  propLogic3 _ _ fact1150 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : TopologyByExample.CountablyMetacompactSpace (ℕ → ℕ) :=
  propLogic3 _ _ fact1178 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact449 fact1179 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(CompactSpace (ℕ → ℕ)) :=
  propLogic13 _ _ Shared03.fact671 («conditional_rule.countable-power-compact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(CompactSpace (sp76)) :=
  propLogic97 _ _ _ fact1181 («conditional_rule.sum-compact» (X := (TopologyByExample.LongLine)) (Y
    := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(ParacompactSpace (sp76)) :=
  propLogic100 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLine)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : PerfectlyNormalSpace TopologyByExample.BingExampleH.Space :=
    inferInstance

private theorem fact1185 : R0Space TopologyByExample.BingExampleH.Space :=
  propLogic4 _ _ fact1184 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : TopologyByExample.ScatteredSpace TopologyByExample.BingExampleH.Space
    := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : T0Space TopologyByExample.BingExampleH.Space :=
  propLogic4 _ _ fact1186 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : T1Space TopologyByExample.BingExampleH.Space :=
  propLogic41 _ _ _ fact1185 fact1187 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem condition1189 : Nonempty TopologyByExample.BingExampleH.Space := by
  have h2554 : Nonempty TopologyByExample.BingExampleH.Space := inferInstance
  exact h2554

private theorem fact1190 : TopologyByExample.HasClosedPoint TopologyByExample.BingExampleH.Space :=
  have _h2555 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic3 _ _ fact1188 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(T0Space (sp46)) :=
  propLogic47 _ _ fact1190 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(T1Space (sp46)) :=
  propLogic1 _ _ fact1191 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(T2Space (sp46)) :=
  propLogic1 _ _ fact1192 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(T25Space (sp46)) :=
  propLogic1 _ _ fact1193 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic0 _ _ fact1194 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ZeroDimensionalSpace TopologyByExample.BingExampleH.Space :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : CompletelyRegularSpace TopologyByExample.BingExampleH.Space :=
  propLogic3 _ _ fact1196 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : RegularSpace TopologyByExample.BingExampleH.Space :=
  propLogic4 _ _ fact1197 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : RegularSpace (sp46) :=
  propLogic81 _ _ _ fact1190 fact1198 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : CompletelyRegularSpace (sp46) :=
  propLogic61 _ _ _ fact1190 fact1197 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : CompletelyNormalSpace TopologyByExample.BingExampleH.Space :=
  propLogic3 _ _ fact1184 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : NormalSpace TopologyByExample.BingExampleH.Space :=
  propLogic4 _ _ fact1201 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : NormalSpace (sp46) :=
  propLogic81 _ _ _ fact1190 fact1202 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : CompletelyNormalSpace (sp46) :=
  propLogic61 _ _ _ fact1190 fact1201 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : PerfectlyNormalSpace (sp46) :=
  propLogic81 _ _ _ fact1190 fact1184 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.BingExampleH.Space)))

private theorem fact1206 : ¬(FirstCountableTopology TopologyByExample.BingExampleH.Space) :=
    TopologyByExample.BingExampleH.not_firstCountableTopology

private theorem fact1207 : ¬(SecondCountableTopology TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1206 (fun _ ↦ «conditional_rule.second-countable-implies-first-countable» (X
    := (TopologyByExample.BingExampleH.Space)))

private theorem fact1208 : ¬(IndiscreteTopology TopologyByExample.BingExampleH.Space) :=
  propLogic0 _ _ fact1207 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(PreconnectedSpace TopologyByExample.BingExampleH.Space) :=
  propLogic38 _ _ _ fact1196 fact1208 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(PreconnectedSpace (sp46)) :=
  propLogic120 _ _ _ fact1190 fact1209 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1209 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  propLogic84 _ _ _ fact1190 fact1211 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.BingExampleH.Space)))

private theorem fact1213 : ¬(ExtremallyDisconnected TopologyByExample.BingExampleH.Space) :=
    TopologyByExample.BingExampleH.not_extremallyDisconnected

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(DiscreteTopology TopologyByExample.BingExampleH.Space) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X
    := (TopologyByExample.BingExampleH.Space)))

private theorem fact1215 : ¬(Subsingleton TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1214 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic8 _ _ _ fact1186 fact1215 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic120 _ _ _ fact1190 fact1216 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.BingExampleH.Space)))

private theorem fact1218 : ¬(TopologyByExample.MetacompactSpace
    TopologyByExample.BingExampleH.Space) := TopologyByExample.BingExampleH.not_metacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(ParacompactSpace TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1218 (fun _ ↦ «conditional_rule.paracompact-implies-metacompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(LocallyConnectedSpace TopologyByExample.BingExampleH.Space) :=
  propLogic38 _ _ _ fact1196 fact1219 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic84 _ _ _ fact1190 fact1220 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(LocallyPathConnectedSpace TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1220 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic84 _ _ _ fact1190 fact1222
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic47 _ _ fact1190 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic24 _ _ fact1190 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact1225 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  propLogic47 _ _ fact1190 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic47 _ _ fact1190 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1228 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic1 _ _ fact1229 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic47 _ _ fact1190 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic0 _ _ fact1191 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp46)))

private theorem fact1233 : ¬(WeaklyLocallyCompactSpace TopologyByExample.BingExampleH.Space) :=
  propLogic10 _ _ _ fact1184 fact1206 (fun _ _ ↦
    «conditional_rule.weakly-locally-compact-perfectly-normal-implies-first-countable» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1234 : ¬(WeaklyLocallyCompactSpace (sp46)) :=
  propLogic84 _ _ _ fact1190 fact1233
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(DiscreteTopology (sp46)) :=
  propLogic0 _ _ fact1234 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp46)))

private theorem fact1236 : ¬(FirstCountableTopology (sp46)) :=
  propLogic120 _ _ _ fact1190 fact1206 («conditional_rule.indiscrete-loop-blowup-first-countable»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic1 _ _ fact1236 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic0 _ _ fact1237 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp46)))

private theorem fact1239 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.BingExampleH.Space :=
  propLogic3 _ _ fact1184 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BingExampleH.Space :=
  propLogic3 _ _ fact1239 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic61 _ _ _ fact1190 fact1240
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1242 : ¬(CountablyCompactSpace TopologyByExample.BingExampleH.Space) :=
  propLogic38 _ _ _ fact1184 fact1206 (fun _ _ ↦
    «conditional_rule.countably-compact-perfectly-normal-implies-first-countable» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(CompactSpace TopologyByExample.BingExampleH.Space) :=
  propLogic0 _ _ fact1242 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(CompactSpace (sp46)) :=
  propLogic120 _ _ _ fact1190 fact1243 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(ParacompactSpace (sp46)) :=
  propLogic84 _ _ _ fact1190 fact1219 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : T0Space (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic14 _ _ Shared02.fact37 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : T0Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1246 Shared00.fact133 fact1247
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : Countable (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic14 _ _ Shared02.fact17 («conditional_rule.open-extension-countable» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (TopologyByExample.Appert)))

private theorem fact1251 : CountablyCompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-compact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(FirstCountableTopology (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic13 _ _ Shared02.fact12 («conditional_rule.open-extension-first-countable» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic9 _ _ _ fact1251 fact1252 (fun _ _ ↦
    «conditional_rule.countably-compact-perfectly-normal-implies-first-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.Appert)))
    :=
  propLogic106 _ _ _ _ fact1249 fact1250 fact1253 (fun _ _ _ ↦
    «conditional_rule.countable-t1-normal-implies-perfectly-normal» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(T1Space (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1254 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (TopologyByExample.Appert)))

private theorem fact1257 : HereditarilyLindelofSpace TopologyByExample.Appert :=
  propLogic4 _ _ Shared02.fact17 (fun _ ↦
    «conditional_rule.countable-implies-hereditarily-lindelof» (X := (TopologyByExample.Appert)))

private theorem fact1258 : TopologyByExample.HereditarilyParacompactSpace TopologyByExample.Appert
    :=
  propLogic6 _ _ _ fact1257 Shared02.fact35 (fun _ _ ↦
    «conditional_rule.hereditarily-lindelof-regular-implies-hereditarily-paracompact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : TopologyByExample.HereditarilyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic18 _ _ fact1258 («conditional_rule.open-extension-hereditarily-paracompact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(FrechetUrysohnSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic32 _ _ Shared02.fact11 («conditional_rule.open-extension-frechet-urysohn-reflects» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(T2Space (TopologyByExample.OpenExtension (TopologyByExample.Appert)))
    :=
  propLogic171 _ _ _ _ fact1256 fact1259 fact1260 (fun _ _ _ ↦
    «conditional_rule.compact-t2-hereditarily-paracompact-implies-frechet-urysohn» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(T2Space (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1261 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact1261 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(T25Space (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1263 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(Finite (TopologyByExample.OpenExtension (TopologyByExample.Appert))) :=
  propLogic13 _ _ Shared02.fact27 («conditional_rule.open-extension-finite» (X :=
    (TopologyByExample.Appert)))

private theorem fact1267 : ¬(Subsingleton (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact1266 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) :=
  propLogic12 _ _ _ fact1265 fact1267 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact1246 fact1268
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.Appert)))

private theorem fact1271 : ¬(LocallyCompactSpace TopologyByExample.Appert) :=
  propLogic0 _ _ Shared02.fact8 (fun _ ↦
    «conditional_rule.locally-compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(LocallyCompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic13 _ _ fact1271 («conditional_rule.open-extension-locally-compact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic39 _ _ _ fact1270 fact1272 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-locally-compact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(RegularSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1273 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic0 _ _ fact1273 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact1246 fact1275
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : NormalSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact469 fact1250
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic14 _ _ Shared02.fact15 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : CompletelyNormalSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact430 fact1278
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : PreconnectedSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact439 fact1281
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact438 fact1283
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic14 _ _ Shared02.fact30 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic8 _ _ _ fact1285 fact1267 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact1246 fact1286 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.LongLine)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic13 _ _ Shared02.fact32 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1288
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic13 _ _ Shared02.fact33 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1290
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) :=
  propLogic129 _ _ _ Shared02.fact31 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1246 fact1292
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic8 _ _ _ fact1284 fact1294 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp15)))

private theorem fact1296 : ¬(TopologyByExample.UltraconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared00.fact681
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic141 _ _ _ _ fact1284 fact1291 fact1296 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp15)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(DiscreteTopology (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact1246 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact1246 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact1306 : TopologyByExample.CountablyParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)) :=
  propLogic3 _ _ fact1306 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact449 fact1307
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(CompactSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(ParacompactSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1246 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact1311 : TopologyByExample.HasClosedPoint (sp59) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(T0Space (sp23)) :=
  propLogic47 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(T1Space (sp23)) :=
  propLogic1 _ _ fact1312 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : TopologyByExample.PathPreconnectedSpace (sp59) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic45 _ _ _ fact1311 fact1314 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic24 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(T2Space (sp23)) :=
  propLogic10 _ _ _ fact1315 fact1316 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(T25Space (sp23)) :=
  propLogic1 _ _ fact1317 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic0 _ _ fact1318 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : RegularSpace (sp59) :=
  propLogic4 _ _ fact1198 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : RegularSpace (sp23) :=
  propLogic45 _ _ _ fact1311 fact1320 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : CompletelyRegularSpace (sp59) :=
  propLogic105 _ _ fact1197 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : CompletelyRegularSpace (sp23) :=
  propLogic43 _ _ _ fact1311 fact1322 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : NormalSpace (sp59) :=
  propLogic80 _ _ _ fact1202 fact1239 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : NormalSpace (sp23) :=
  propLogic45 _ _ _ fact1311 fact1324 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : PerfectlyNormalSpace (sp59) :=
  propLogic14 _ _ fact1184 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : CompletelyNormalSpace (sp59) :=
  propLogic3 _ _ fact1326 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : CompletelyNormalSpace (sp23) :=
  propLogic43 _ _ _ fact1311 fact1327 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : PerfectlyNormalSpace (sp23) :=
  propLogic45 _ _ _ fact1311 fact1326 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : PreconnectedSpace (sp59) :=
  propLogic3 _ _ fact1314 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : PreconnectedSpace (sp23) :=
  propLogic43 _ _ _ fact1311 fact1330 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(LocallyConnectedSpace (sp59)) :=
  propLogic32 _ _ fact1220 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(LocallyConnectedSpace (sp23)) :=
  propLogic46 _ _ _ fact1311 fact1332 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(LocallyPathConnectedSpace (sp59)) :=
  propLogic32 _ _ fact1222 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic46 _ _ _ fact1311 fact1334
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic47 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic24 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact1337 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic47 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic47 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic0 _ _ fact1340 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic1 _ _ fact1317 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic47 _ _ fact1311 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic0 _ _ fact1312 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp23)))

private theorem fact1345 : ¬(WeaklyLocallyCompactSpace (sp59)) :=
  propLogic107 _ _ fact1243 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1346 : ¬(WeaklyLocallyCompactSpace (sp23)) :=
  propLogic46 _ _ _ fact1311 fact1345
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(DiscreteTopology (sp23)) :=
  propLogic0 _ _ fact1346 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp23)))

private theorem fact1348 : ¬(FirstCountableTopology (sp59)) :=
  propLogic13 _ _ fact1206 («conditional_rule.uniform-cone-first-countable» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1349 : ¬(FirstCountableTopology (sp23)) :=
  propLogic44 _ _ _ fact1311 fact1348 («conditional_rule.indiscrete-tail-blowup-first-countable» (X
    := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic1 _ _ fact1349 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic0 _ _ fact1350 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic105 _ _ fact1240 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic43 _ _ _ fact1311 fact1352
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(CompactSpace (sp59)) :=
  propLogic32 _ _ fact1243 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(CompactSpace (sp23)) :=
  propLogic44 _ _ _ fact1311 fact1354 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(ParacompactSpace (sp59)) :=
  propLogic13 _ _ fact1219 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(ParacompactSpace (sp23)) :=
  propLogic46 _ _ _ fact1311 fact1356 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(T0Space (sp24)) :=
  propLogic107 _ _ fact1191 («conditional_rule.uniform-cone-t0» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(T1Space (sp24)) :=
  propLogic107 _ _ fact1192 («conditional_rule.uniform-cone-t1» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(T2Space (sp24)) :=
  propLogic32 _ _ fact1193 («conditional_rule.uniform-cone-t2-reflection» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(T25Space (sp24)) :=
  propLogic107 _ _ fact1194 («conditional_rule.uniform-cone-urysohn» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic107 _ _ fact1195 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : RegularSpace (sp24) :=
  propLogic4 _ _ fact1199 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : CompletelyRegularSpace (sp24) :=
  propLogic105 _ _ fact1200 («conditional_rule.uniform-cone-completely-regular» (X := (sp46)))

private theorem fact1365 : TopologyByExample.CountablyParacompactSpace (sp46) :=
  propLogic3 _ _ fact1205 (fun _ ↦
    «conditional_rule.perfectly-normal-implies-countably-paracompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : NormalSpace (sp24) :=
  propLogic80 _ _ _ fact1203 fact1365 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : PerfectlyNormalSpace (sp24) :=
  propLogic14 _ _ fact1205 («conditional_rule.uniform-cone-perfectly-normal» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : CompletelyNormalSpace (sp24) :=
  propLogic3 _ _ fact1367 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : PreconnectedSpace (sp24) :=
  propLogic3 _ _ fact1369 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(LocallyConnectedSpace (sp24)) :=
  propLogic32 _ _ fact1221 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic32 _ _ fact1223 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic0 _ _ fact1373 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp24)))

private theorem condition1375 : Nonempty (sp46) := by
  have h2917 : Nonempty (sp46) := inferInstance
  exact h2917

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h2918 : Nonempty (sp46) := condition1375
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact1376 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  have _h2923 : Nonempty (sp46) := condition1375
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic1 _ _ fact1359 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic1 _ _ fact1359 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic1 _ _ fact1360 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(ZeroDimensionalSpace (sp24)) :=
  have _h2932 : Nonempty (sp46) := condition1375
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  have _h2935 : Nonempty (sp46) := condition1375
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic32 _ _ fact1237 («conditional_rule.uniform-cone-metrizable-reflection» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(DiscreteTopology (sp24)) :=
  propLogic0 _ _ fact1384 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic32 _ _ fact1238 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : TopologyByExample.CountablyMetacompactSpace (sp24) :=
  propLogic105 _ _ fact1241 («conditional_rule.uniform-cone-countably-metacompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(CompactSpace (sp24)) :=
  propLogic32 _ _ fact1244 («conditional_rule.uniform-cone-compact-reflection» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(ParacompactSpace (sp24)) :=
  propLogic13 _ _ fact1245 («conditional_rule.uniform-cone-paracompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : T0Space (sp59) :=
  propLogic105 _ _ fact1187 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : T1Space (sp59) :=
  propLogic105 _ _ fact1188 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : TotallySeparatedSpace TopologyByExample.BingExampleH.Space :=
  propLogic42 _ _ _ fact1196 fact1187 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : T2Space TopologyByExample.BingExampleH.Space :=
  propLogic3 _ _ fact1392 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : T2Space (sp59) :=
  propLogic4 _ _ fact1393 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : T25Space TopologyByExample.BingExampleH.Space :=
  propLogic4 _ _ fact1392 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : T25Space (sp59) :=
  propLogic105 _ _ fact1395 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BingExampleH.Space :=
  propLogic6 _ _ _ fact1197 fact1187 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : TopologyByExample.FunctionallyHausdorffSpace (sp59) :=
  propLogic105 _ _ fact1397 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : TopologyByExample.ArcConnectedSpace (sp59) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1334 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  have _h2972 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1401 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h2977 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1404 : ¬(Subsingleton (sp59)) :=
  propLogic1 _ _ fact1401 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic48 _ _ _ fact1314 fact1404 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1206 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic32 _ _ fact1406 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(DiscreteTopology (sp59)) :=
  propLogic0 _ _ fact1407 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic9 _ _ _ fact1330 fact1408 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic1 _ _ fact1409 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(ZeroDimensionalSpace (sp59)) :=
  have _h2994 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  have _h2997 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic0 _ _ fact1406 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic32 _ _ fact1413 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1415 : TopologyByExample.HasClosedPoint (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : T0Space (sp50) :=
  propLogic14 _ _ Shared02.fact122 («conditional_rule.open-extension-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : T0Space (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1415 Shared00.fact133 fact1416
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(T1Space (sp50)) :=
  have _h3011 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(T1Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1415 fact1418 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(T2Space (sp50)) :=
  have _h3016 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(T2Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1415 fact1420 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(T25Space (sp50)) :=
  have _h3021 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(T25Space (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1415 fact1422 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp50)) :=
  have _h3026 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact1415 fact1424
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(RegularSpace (sp50)) :=
  have _h3031 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(RegularSpace (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1415 fact1426 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(CompletelyRegularSpace (sp50)) :=
  have _h3036 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact1415 fact1428
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : NormalSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : NormalSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact469 fact1430
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : CompletelyNormalSpace (sp50) :=
  propLogic14 _ _ Shared02.fact106 («conditional_rule.open-extension-completely-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : CompletelyNormalSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact430 fact1432
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : PreconnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : PreconnectedSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact439 fact1435
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : TopologyByExample.PathPreconnectedSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact438 fact1437
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TopologyByExample.ArcConnectedSpace (sp50)) :=
  have _h3059 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic24 _ _ Shared02.fact93
    («conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 fact1415 fact1439 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : LocallyConnectedSpace (sp50) :=
  propLogic14 _ _ Shared02.fact123 («conditional_rule.open-extension-locally-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : LocallyConnectedSpace (sp11) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact420 fact1441
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(LocallyPathConnectedSpace (sp50)) :=
  propLogic13 _ _ Shared02.fact127 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1415 fact1443
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp50)) :=
  propLogic129 _ _ _ Shared02.fact128 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 fact1415 fact1445
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(TopologyByExample.HasDispersionPoint (sp50)) :=
  propLogic62 _ _ Shared02.fact131 («conditional_rule.open-extension-dispersion-point» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem condition1448 : Nontrivial TopologyByExample.LongLine := by
  have h3077 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h3077

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h3078 : Nontrivial TopologyByExample.LongLine := condition1448
  propLogic69 _ _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact439 fact1435 fact1447
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact1449 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(DiscreteTopology (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact1415 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

private theorem fact1460 : TopologyByExample.CountablyParacompactSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : TopologyByExample.CountablyMetacompactSpace (sp50) :=
  propLogic3 _ _ fact1460 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact449 fact1461
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(CompactSpace (sp11)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(ParacompactSpace (sp11)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(T0Space (sp53)) :=
  propLogic47 _ _ Shared02.fact157 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(T1Space (sp53)) :=
  propLogic1 _ _ fact1465 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : TopologyByExample.PathPreconnectedSpace (sp53) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact139
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic24 _ _ Shared02.fact157 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(T2Space (sp53)) :=
  propLogic10 _ _ _ fact1467 fact1468 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(T25Space (sp53)) :=
  propLogic1 _ _ fact1469 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic0 _ _ fact1470 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : RegularSpace (sp53) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact160
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : CompletelyRegularSpace (sp53) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact149
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : NormalSpace (sp53) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact147
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : CompletelyNormalSpace (sp53) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact146
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : PerfectlyNormalSpace (sp53) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact145
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : PreconnectedSpace (sp53) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact137
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : LocallyConnectedSpace (sp53) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact159
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : LocallyPathConnectedSpace (sp53) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact138
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic47 _ _ Shared02.fact157
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic24 _ _ Shared02.fact157 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact1481 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  propLogic47 _ _ Shared02.fact157
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic47 _ _ Shared02.fact157
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic0 _ _ fact1484 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic1 _ _ fact1469 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic47 _ _ Shared02.fact157 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic0 _ _ fact1465 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(DiscreteTopology (sp53)) :=
  propLogic0 _ _ fact1487 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(ParacompactSpace (sp53)) :=
  propLogic84 _ _ _ Shared02.fact157 Shared02.fact141
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic0 _ _ fact1490 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic0 _ _ fact1491 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact151
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(CompactSpace (sp53)) :=
  propLogic120 _ _ _ Shared02.fact157 Shared02.fact142
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(T0Space (sp52)) :=
  propLogic47 _ _ Shared02.fact157 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(T1Space (sp52)) :=
  propLogic1 _ _ fact1495 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : LocallyPathConnectedSpace (sp52) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact138
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic47 _ _ Shared02.fact157
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(T2Space (sp52)) :=
  propLogic10 _ _ _ fact1497 fact1498 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(T25Space (sp52)) :=
  propLogic1 _ _ fact1499 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic0 _ _ fact1500 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : RegularSpace (sp52) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact160
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : CompletelyRegularSpace (sp52) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact149
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : NormalSpace (sp52) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact147
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : CompletelyNormalSpace (sp52) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact146
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : PerfectlyNormalSpace (sp52) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact145
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : PreconnectedSpace (sp52) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact137
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : TopologyByExample.PathPreconnectedSpace (sp52) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact139
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : TopologyByExample.ArcConnectedSpace (sp52) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact140
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : LocallyConnectedSpace (sp52) :=
  propLogic81 _ _ _ Shared02.fact157 Shared02.fact159
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic24 _ _ Shared02.fact157 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1511 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  propLogic47 _ _ Shared02.fact157
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic47 _ _ Shared02.fact157
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic0 _ _ fact1514 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic1 _ _ fact1499 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic47 _ _ Shared02.fact157 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic0 _ _ fact1495 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(DiscreteTopology (sp52)) :=
  propLogic0 _ _ fact1517 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(ParacompactSpace (sp52)) :=
  propLogic84 _ _ _ Shared02.fact157 Shared02.fact141
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic0 _ _ fact1520 (fun _ ↦ «conditional_rule.metrizable-implies-paracompact» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic0 _ _ fact1521 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic61 _ _ _ Shared02.fact157 Shared02.fact151
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(CompactSpace (sp52)) :=
  propLogic120 _ _ _ Shared02.fact157 Shared02.fact142
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.BingHArcSpace) :=
  propLogic38 _ _ _ Shared02.fact158 Shared02.fact152 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.BingHArcSpace)
    :=
  propLogic1 _ _ fact1525 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.BingHArcSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : T0Space (sp71) :=
  propLogic138 _ _ _ Shared00.fact1012 fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : T1Space (sp71) :=
  propLogic138 _ _ _ Shared00.fact1011 fact1134 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : T2Space (sp71) :=
  propLogic138 _ _ _ Shared00.fact994 fact1136 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : T25Space (sp71) :=
  propLogic138 _ _ _ Shared00.fact993 fact1138 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1007 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(RegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1000 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1001 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(NormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact997 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(CompletelyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact998 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1010 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

private theorem condition1537 : Nonempty TopologyByExample.RoyLattice.Space := by
  have h3255 : Nonempty TopologyByExample.RoyLattice.Space := inferInstance
  exact h3255

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(PreconnectedSpace (sp71)) :=
  have _h3256 : Nonempty TopologyByExample.RoyLattice.Space := condition1537
  have _h3257 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RoyLattice.Space))
    (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h3260 : Nonempty TopologyByExample.RoyLattice.Space := condition1537
  have _h3261 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact1539 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(LocallyConnectedSpace (sp71)) :=
  propLogic97 _ _ _ fact1159 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic97 _ _ _ fact1161 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic97 _ _ _ fact1163 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact1538 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic1 _ _ fact1544 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h3276 : Nonempty TopologyByExample.RoyLattice.Space := condition1537
  have _h3277 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : TopologyByExample.TotallyPathDisconnectedSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact277 («conditional_rule.countable-power-totally-path-disconnected» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : TopologyByExample.TotallyPathDisconnectedSpace (sp71) :=
  propLogic138 _ _ _ Shared00.fact1014 fact1547 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1013 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1015 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1016 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  propLogic97 _ _ _ fact1172 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(DiscreteTopology (sp71)) :=
  propLogic97 _ _ _ fact1174 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1008 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact991 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic138 _ _ _ Shared00.fact1004 fact1179 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(CompactSpace (sp71)) :=
  propLogic97 _ _ _ fact1181 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(ParacompactSpace (sp71)) :=
  propLogic100 _ _ _ Shared00.fact1009 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : T0Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact122 Shared02.fact839
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : T1Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact110 Shared02.fact799
    («conditional_rule.wedge-t1» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : T2Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact108 Shared02.fact798
    («conditional_rule.wedge-t2» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(T25Space (sp25)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(RegularSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(NormalSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact809
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : PreconnectedSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact113 Shared02.fact820
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : LocallyConnectedSpace (sp25) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact123 Shared02.fact826
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  propLogic8 _ _ _ fact1572 fact1575 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic8 _ _ _ fact1572 fact1570 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : TopologyByExample.TotallyPathDisconnectedSpace (sp25) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact93 Shared02.fact800
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(DiscreteTopology (sp25)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact115 Shared01.fact481
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(CompactSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(ParacompactSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 Shared01.fact485 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (TopologyByExample.KirchSpace)))

private theorem fact1589 : T0Space (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1164 Shared01.fact861 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : T0Space (sp30) :=
  propLogic138 _ _ _ fact1589 fact1132 («conditional_rule.sum-t0» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1591 : T1Space (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1166 Shared01.fact829 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : T1Space (sp30) :=
  propLogic138 _ _ _ fact1591 fact1134 («conditional_rule.sum-t1» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1593 : T2Space (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1167 Shared01.fact864 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : T2Space (sp30) :=
  propLogic138 _ _ _ fact1593 fact1136 («conditional_rule.sum-t2» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1595 : T25Space (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1174 Shared01.fact876 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : T25Space (sp30) :=
  propLogic138 _ _ _ fact1595 fact1138 («conditional_rule.sum-urysohn» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1597 : TopologyByExample.FunctionallyHausdorffSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1154 Shared01.fact849 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : TopologyByExample.FunctionallyHausdorffSpace (sp30) :=
  propLogic138 _ _ _ fact1597 fact1140 («conditional_rule.sum-functionally-hausdorff» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1599 : RegularSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1163 Shared01.fact853 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : RegularSpace (sp30) :=
  propLogic138 _ _ _ fact1599 fact1142 («conditional_rule.sum-regular» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1601 : CompletelyRegularSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1145 Shared01.fact839 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : CompletelyRegularSpace (sp30) :=
  propLogic138 _ _ _ fact1601 fact1144 («conditional_rule.sum-completely-regular» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1603 : TopologyByExample.CountablyParacompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
  propLogic138 _ _ _ Shared03.fact137 Shared03.fact1148
    («conditional_rule.sum-countably-paracompact» (X := (TopologyByExample.ErdosNormExtension)) (Y
    := (TopologyByExample.OmegaOne)))

private theorem fact1604 : NormalSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic166 _ _ _ _ _ _ _ _ _ _ _ Shared03.fact1158 fact1603 Shared01.fact843 Shared01.fact853
    Shared01.fact854 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : NormalSpace (sp30) :=
  propLogic138 _ _ _ fact1604 fact1148 («conditional_rule.sum-normal» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1606 : ¬(CompletelyNormalSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  propLogic98 _ _ _ _ _ _ _ _ _ Shared03.fact1162 Shared01.fact829 Shared01.fact833
    Shared01.fact835 («conditional_rule.product-first-countable-not-completely-normal» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic100 _ _ _ fact1606 («conditional_rule.sum-completely-normal» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem condition1608 : Nonempty (ℕ → Bool) := by
  have h3403 : Nonempty (ℕ → Bool) := inferInstance
  exact h3403

private theorem fact1609 : ¬(PerfectlyNormalSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  have _h3404 : Nonempty (ℕ → Bool) := condition1608
  propLogic28 _ _ Shared03.fact1162 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic100 _ _ _ fact1609 («conditional_rule.sum-perfectly-normal» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem condition1611 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) := by
  have h3410 : Nonempty TopologyByExample.ErdosNormExtension := condition883
  let : Nonempty TopologyByExample.ErdosNormExtension := h3410
  have h3409 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
    inferInstance
  exact h3409

private theorem condition1612 : Nonempty (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) := by
  have h3411 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
    condition1611
  let : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) := h3411
  have h3412 : Nonempty (ℕ → Bool) := condition1608
  let : Nonempty (ℕ → Bool) := h3412
  have h3408 : Nonempty (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) ×
    (ℕ → Bool)) := inferInstance
  exact h3408

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(PreconnectedSpace (sp30)) :=
  have _h3413 : Nonempty (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) ×
    (ℕ → Bool)) := condition1612
  have _h3414 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  have _h3417 : Nonempty (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) ×
    (ℕ → Bool)) := condition1612
  have _h3418 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic0 _ _ fact1614 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic97 _ _ _ fact1159 («conditional_rule.sum-locally-connected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic97 _ _ _ fact1161 («conditional_rule.sum-locally-path-connected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic97 _ _ _ fact1163 («conditional_rule.sum-locally-arc-connected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic0 _ _ fact1613 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact1619 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  have _h3433 : Nonempty (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) ×
    (ℕ → Bool)) := condition1612
  have _h3434 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1622 : TopologyByExample.TotallyPathDisconnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1171 Shared01.fact871 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : TopologyByExample.TotallyPathDisconnectedSpace (sp30) :=
  propLogic138 _ _ _ fact1622 fact1547 («conditional_rule.sum-totally-path-disconnected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1624 : TotallyDisconnectedSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic5 _ _ _ Shared03.fact1169 Shared01.fact868 (fun _ _ ↦
    «conditional_rule.product-totally-disconnected.forward» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : TotallyDisconnectedSpace (ℕ → ℕ) :=
  propLogic14 _ _ Shared02.fact276 («conditional_rule.countable-power-totally-disconnected» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : TotallyDisconnectedSpace (sp30) :=
  propLogic138 _ _ _ fact1624 fact1625 («conditional_rule.sum-totally-disconnected» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1627 : ¬(TotallySeparatedSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  have _h3448 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
    condition1611
  have _h3449 : Nonempty (ℕ → Bool) := condition1608
  propLogic100 _ _ _ Shared03.fact1172 («conditional_rule.product-totally-separated» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic100 _ _ _ fact1627 («conditional_rule.sum-totally-separated» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1629 : ¬(ZeroDimensionalSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  have _h3454 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
    condition1611
  have _h3455 : Nonempty (ℕ → Bool) := condition1608
  propLogic100 _ _ _ Shared03.fact1175 («conditional_rule.product-zero-dimensional» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic100 _ _ _ fact1629 («conditional_rule.sum-zero-dimensional» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic97 _ _ _ fact1172 («conditional_rule.sum-scattered» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(DiscreteTopology (sp30)) :=
  propLogic97 _ _ _ fact1174 («conditional_rule.sum-discrete» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1633 : ¬(TopologicalSpace.MetrizableSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  have _h3464 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
    condition1611
  have _h3465 : Nonempty (ℕ → Bool) := condition1608
  propLogic100 _ _ _ Shared03.fact1155 («conditional_rule.product-metrizable» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic100 _ _ _ fact1633 («conditional_rule.sum-metrizable» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1635 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  have _h3470 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) :=
    condition1611
  have _h3471 : Nonempty (ℕ → Bool) := condition1608
  propLogic100 _ _ _ Shared03.fact1139 («conditional_rule.product-completely-metrizable» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic100 _ _ _ fact1635 («conditional_rule.sum-completely-metrizable» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1637 : TopologyByExample.CountablyMetacompactSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) :=
  propLogic172 _ _ _ _ _ Shared03.fact1150 Shared01.fact843
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic138 _ _ _ fact1637 fact1179 («conditional_rule.sum-countably-metacompact» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(CompactSpace (sp30)) :=
  propLogic97 _ _ _ fact1181 («conditional_rule.sum-compact» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1640 : ¬(ParacompactSpace (((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool))) :=
  have _h3482 : Nonempty (ℕ → Bool) := condition1608
  propLogic28 _ _ Shared03.fact1161 («conditional_rule.product-paracompact-first-factor» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne))) (Y := (ℕ → Bool)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(ParacompactSpace (sp30)) :=
  propLogic100 _ _ _ fact1640 («conditional_rule.sum-paracompact» (X :=
    (((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool))) (Y :=
    (ℕ → ℕ)))

private theorem fact1642 : T0Space ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact144 fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : T0Space (sp33) :=
  propLogic138 _ _ _ fact1642 fact1187 («conditional_rule.sum-t0» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1644 : T1Space ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact133 fact1134 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : T1Space (sp33) :=
  propLogic138 _ _ _ fact1644 fact1188 («conditional_rule.sum-t1» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1646 : T2Space ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact130 fact1136 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : T2Space (sp33) :=
  propLogic138 _ _ _ fact1646 fact1393 («conditional_rule.sum-t2» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1648 : T25Space ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact147 fact1138 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : T25Space (sp33) :=
  propLogic138 _ _ _ fact1648 fact1395 («conditional_rule.sum-urysohn» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1650 : TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact140 fact1140 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : TopologyByExample.FunctionallyHausdorffSpace (sp33) :=
  propLogic138 _ _ _ fact1650 fact1397 («conditional_rule.sum-functionally-hausdorff» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1652 : RegularSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact141 fact1142 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : RegularSpace (sp33) :=
  propLogic138 _ _ _ fact1652 fact1198 («conditional_rule.sum-regular» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1654 : CompletelyRegularSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ)) :=
  propLogic138 _ _ _ Shared03.fact135 fact1144 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : CompletelyRegularSpace (sp33) :=
  propLogic138 _ _ _ fact1654 fact1197 («conditional_rule.sum-completely-regular» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1656 : NormalSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact131 fact1148 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : NormalSpace (sp33) :=
  propLogic138 _ _ _ fact1656 fact1202 («conditional_rule.sum-normal» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1658 : CompletelyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ)) :=
  propLogic138 _ _ _ Shared03.fact128 fact1151 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : CompletelyNormalSpace (sp33) :=
  propLogic138 _ _ _ fact1658 fact1201 («conditional_rule.sum-completely-normal» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1660 : PerfectlyNormalSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))
    :=
  propLogic138 _ _ _ Shared03.fact127 fact1150 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : PerfectlyNormalSpace (sp33) :=
  propLogic138 _ _ _ fact1660 fact1184 («conditional_rule.sum-perfectly-normal» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem condition1662 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) := by
  have h3527 : Nonempty TopologyByExample.ErdosNormExtension := condition883
  let : Nonempty TopologyByExample.ErdosNormExtension := h3527
  have h3526 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) := inferInstance
  exact h3526

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(PreconnectedSpace (sp33)) :=
  have _h3528 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) := condition1662
  have _h3529 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-connected» (X := ((TopologyByExample.ErdosNormExtension)
    ⊕ (ℕ → ℕ))) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  have _h3532 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) := condition1662
  have _h3533 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact1664 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic97 _ _ _ fact1220 («conditional_rule.sum-locally-connected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic97 _ _ _ fact1222 («conditional_rule.sum-locally-path-connected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic39 _ _ _ fact1186 fact1214 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic97 _ _ _ fact1668 («conditional_rule.sum-locally-arc-connected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic0 _ _ fact1663 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact1670 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  have _h3550 : Nonempty ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) := condition1662
  have _h3551 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1673 : TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact145 fact1547 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : TotallyDisconnectedSpace TopologyByExample.BingExampleH.Space :=
  propLogic3 _ _ fact1392 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BingExampleH.Space :=
  propLogic4 _ _ fact1674 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : TopologyByExample.TotallyPathDisconnectedSpace (sp33) :=
  propLogic138 _ _ _ fact1673 fact1675 («conditional_rule.sum-totally-path-disconnected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1677 : TotallyDisconnectedSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ)) :=
  propLogic138 _ _ _ Shared03.fact132 fact1625 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : TotallyDisconnectedSpace (sp33) :=
  propLogic138 _ _ _ fact1677 fact1674 («conditional_rule.sum-totally-disconnected» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1679 : ¬(TotallySeparatedSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ))) :=
  propLogic100 _ _ _ Shared03.fact146 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic100 _ _ _ fact1679 («conditional_rule.sum-totally-separated» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1681 : ¬(ZeroDimensionalSpace ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ))) :=
  propLogic100 _ _ _ Shared03.fact148 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic100 _ _ _ fact1681 («conditional_rule.sum-zero-dimensional» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1683 : ¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) :=
  propLogic97 _ _ _ fact1172 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic100 _ _ _ fact1683 («conditional_rule.sum-scattered» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(DiscreteTopology (sp33)) :=
  propLogic97 _ _ _ fact1214 («conditional_rule.sum-discrete» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic97 _ _ _ fact1406 («conditional_rule.sum-metrizable» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic97 _ _ _ fact1413 («conditional_rule.sum-completely-metrizable» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1688 : TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) :=
  propLogic138 _ _ _ Shared03.fact138 fact1179 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ErdosNormExtension)) (Y := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic138 _ _ _ fact1688 fact1240 («conditional_rule.sum-countably-metacompact» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(CompactSpace (sp33)) :=
  propLogic97 _ _ _ fact1243 («conditional_rule.sum-compact» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(ParacompactSpace (sp33)) :=
  propLogic97 _ _ _ fact1219 («conditional_rule.sum-paracompact» (X :=
    ((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ))) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : T0Space (sp49) :=
  propLogic138 _ _ _ fact1187 Shared02.fact239 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : T1Space (sp49) :=
  propLogic138 _ _ _ fact1188 Shared02.fact219 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : T2Space (sp49) :=
  propLogic138 _ _ _ fact1393 Shared02.fact217 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : T25Space (sp49) :=
  propLogic138 _ _ _ fact1395 Shared02.fact241 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : TopologyByExample.FunctionallyHausdorffSpace (sp49) :=
  propLogic138 _ _ _ fact1397 Shared02.fact228 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : RegularSpace (sp49) :=
  propLogic138 _ _ _ fact1198 Shared02.fact234 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : CompletelyRegularSpace (sp49) :=
  propLogic138 _ _ _ fact1197 Shared02.fact221 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : NormalSpace (sp49) :=
  propLogic138 _ _ _ fact1202 Shared02.fact218 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : CompletelyNormalSpace (sp49) :=
  propLogic138 _ _ _ fact1201 Shared02.fact214 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : PerfectlyNormalSpace (sp49) :=
  propLogic138 _ _ _ fact1184 Shared02.fact213 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(PreconnectedSpace (sp49)) :=
  have _h3612 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  have _h3613 : Nonempty TopologyByExample.CompleteErdos := condition914
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.BingExampleH.Space))
    (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h3616 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  have _h3617 : Nonempty TopologyByExample.CompleteErdos := condition914
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1703 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(LocallyConnectedSpace (sp49)) :=
  propLogic100 _ _ _ fact1220 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic100 _ _ _ fact1222 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic100 _ _ _ fact1668 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1702 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1708 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h3632 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  have _h3633 : Nonempty TopologyByExample.CompleteErdos := condition914
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : TopologyByExample.TotallyPathDisconnectedSpace (sp49) :=
  propLogic138 _ _ _ fact1675 Shared02.fact240 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : TotallyDisconnectedSpace (sp49) :=
  propLogic138 _ _ _ fact1674 Shared02.fact222 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : TotallySeparatedSpace (sp49) :=
  propLogic138 _ _ _ fact1392 Shared02.fact216 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic97 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic97 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(DiscreteTopology (sp49)) :=
  propLogic100 _ _ _ fact1214 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic100 _ _ _ fact1406 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic100 _ _ _ fact1413 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic138 _ _ _ fact1240 Shared02.fact227 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(CompactSpace (sp49)) :=
  propLogic100 _ _ _ fact1243 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(ParacompactSpace (sp49)) :=
  propLogic100 _ _ _ fact1219 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BingExampleH.Space)) (Y := (TopologyByExample.CompleteErdos)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(T0Space (sp64)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(T1Space (sp64)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(T2Space (sp64)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(T25Space (sp64)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : RegularSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact704 fact1198 («conditional_rule.sum-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : CompletelyRegularSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact681 fact1197 («conditional_rule.sum-completely-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : NormalSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact696 fact1202 («conditional_rule.sum-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : CompletelyNormalSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact676 fact1201 («conditional_rule.sum-completely-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : PerfectlyNormalSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact675 fact1184 («conditional_rule.sum-perfectly-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(PreconnectedSpace (sp64)) :=
  have _h3678 : Nonempty (WithTopology Bool ⊤) := condition11
  have _h3679 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h3682 : Nonempty (WithTopology Bool ⊤) := condition11
  have _h3683 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1733 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(LocallyConnectedSpace (sp64)) :=
  propLogic93 _ _ _ fact1220 («conditional_rule.sum-locally-connected» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic93 _ _ _ fact1222 («conditional_rule.sum-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic93 _ _ _ fact1668 («conditional_rule.sum-locally-arc-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact1732 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact1738 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h3698 : Nonempty (WithTopology Bool ⊤) := condition11
  have _h3699 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ZeroDimensionalSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact680 fact1196 («conditional_rule.sum-zero-dimensional» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(DiscreteTopology (sp64)) :=
  propLogic93 _ _ _ fact1214 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic93 _ _ _ fact1406 («conditional_rule.sum-metrizable» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic93 _ _ _ fact1413 («conditional_rule.sum-completely-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic137 _ _ _ Shared03.fact1180 fact1240 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(CompactSpace (sp64)) :=
  propLogic93 _ _ _ fact1243 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(ParacompactSpace (sp64)) :=
  propLogic93 _ _ _ fact1219 («conditional_rule.sum-paracompact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : T0Space (sp72) :=
  propLogic137 _ _ _ Shared03.fact784 fact1187 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : T1Space (sp72) :=
  propLogic137 _ _ _ Shared03.fact760 fact1188 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : T2Space (sp72) :=
  propLogic137 _ _ _ Shared03.fact759 fact1393 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : T25Space (sp72) :=
  propLogic137 _ _ _ Shared03.fact1060 fact1395 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : TopologyByExample.FunctionallyHausdorffSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact1057 fact1397 («conditional_rule.sum-functionally-hausdorff» (X
    := (ℚ)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : RegularSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact780 fact1198 («conditional_rule.sum-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : CompletelyRegularSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact782 fact1197 («conditional_rule.sum-completely-regular» (X :=
    (ℚ)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : NormalSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact779 fact1202 («conditional_rule.sum-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : CompletelyNormalSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact1052 fact1201 («conditional_rule.sum-completely-normal» (X :=
    (ℚ)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : PerfectlyNormalSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact1051 fact1184 («conditional_rule.sum-perfectly-normal» (X := (ℚ))
    (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(PreconnectedSpace (sp72)) :=
  have _h3744 : Nonempty ℚ := condition976
  have _h3745 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h3748 : Nonempty ℚ := condition976
  have _h3749 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact1763 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(LocallyConnectedSpace (sp72)) :=
  propLogic93 _ _ _ fact1220 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(LocallyPathConnectedSpace (sp72)) :=
  propLogic93 _ _ _ fact1222 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic93 _ _ _ fact1668 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact1762 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic1 _ _ fact1768 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h3764 : Nonempty ℚ := condition976
  have _h3765 : Nonempty TopologyByExample.BingExampleH.Space := condition1189
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : TopologyByExample.TotallyPathDisconnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact1059 fact1675 («conditional_rule.sum-totally-path-disconnected»
    (X := (ℚ)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : TotallyDisconnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact786 fact1674 («conditional_rule.sum-totally-disconnected» (X :=
    (ℚ)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : TotallySeparatedSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact785 fact1392 («conditional_rule.sum-totally-separated» (X := (ℚ))
    (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ZeroDimensionalSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact783 fact1196 («conditional_rule.sum-zero-dimensional» (X := (ℚ))
    (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic68 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(DiscreteTopology (sp72)) :=
  propLogic93 _ _ _ fact1214 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic93 _ _ _ fact1406 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic93 _ _ _ fact1413 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic137 _ _ _ Shared03.fact1054 fact1240 («conditional_rule.sum-countably-metacompact» (X :=
    (ℚ)) (Y := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(CompactSpace (sp72)) :=
  propLogic93 _ _ _ fact1243 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(ParacompactSpace (sp72)) :=
  propLogic93 _ _ _ fact1219 («conditional_rule.sum-paracompact» (X := (ℚ)) (Y :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic0 _ _ fact1209 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1782 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.BingExampleH.Space)))

private theorem fact1784 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic171 _ _ _ _ fact1197 fact1239 fact1242 (fun _ _ _ ↦
    «conditional_rule.pseudocompact-countably-paracompact-countably-compact» (X :=
    (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BingExampleH.Space) :=
  propLogic1 _ _ fact1784 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (TopologyByExample.BingExampleH.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : T0Space (sp79) :=
  propLogic137 _ _ _ fact1132 Shared01.fact103 («conditional_rule.sum-t0» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : T1Space (sp79) :=
  propLogic137 _ _ _ fact1134 Shared01.fact95 («conditional_rule.sum-t1» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(T2Space (sp79)) :=
  propLogic93 _ _ _ Shared01.fact90 («conditional_rule.sum-t2» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(T25Space (sp79)) :=
  propLogic93 _ _ _ Shared01.fact104 («conditional_rule.sum-urysohn» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact112 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ → ℕ))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(RegularSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact105 («conditional_rule.sum-regular» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(CompletelyRegularSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact106 («conditional_rule.sum-completely-regular» (X := (ℕ → ℕ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(NormalSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact101 («conditional_rule.sum-normal» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(CompletelyNormalSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact102 («conditional_rule.sum-completely-normal» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(PerfectlyNormalSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact121 («conditional_rule.sum-perfectly-normal» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

private theorem condition1796 : Nonempty (CofiniteTopology ℝ) := by
  have h3820 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h3821 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h3820
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h3821
  have h3822 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h3820
    let h_uncountable := h3821
    exact (inferInstance))
  let : Infinite ℝ := h3822
  have h3819 : Nonempty (CofiniteTopology ℝ) := (by
    let X := ℝ
    let h_continuum := h3820
    let h_uncountable := h3821
    let h_infinite := h3822
    exact (inferInstance))
  exact h3819

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(PreconnectedSpace (sp79)) :=
  have _h3818 : Nonempty (ℕ → ℕ) := condition1155
  have _h3823 : Nonempty (CofiniteTopology ℝ) := condition1796
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℕ → ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(TopologyByExample.PathPreconnectedSpace (sp79)) :=
  have _h3826 : Nonempty (ℕ → ℕ) := condition1155
  have _h3827 : Nonempty (CofiniteTopology ℝ) := condition1796
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℕ → ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(TopologyByExample.ArcConnectedSpace (sp79)) :=
  propLogic0 _ _ fact1798 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(LocallyConnectedSpace (sp79)) :=
  propLogic68 _ _ _ fact1159 («conditional_rule.sum-locally-connected» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(LocallyPathConnectedSpace (sp79)) :=
  propLogic68 _ _ _ fact1161 («conditional_rule.sum-locally-path-connected» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp79)) :=
  propLogic68 _ _ _ fact1163 («conditional_rule.sum-locally-arc-connected» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(TopologyByExample.BiconnectedSpace (sp79)) :=
  propLogic0 _ _ fact1797 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact125 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ →
    ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(TopologyByExample.HasDispersionPoint (sp79)) :=
  propLogic12 _ _ _ fact1787 fact1804 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp79)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TopologyByExample.StronglyConnectedSpace (sp79)) :=
  have _h3844 : Nonempty (ℕ → ℕ) := condition1155
  have _h3845 : Nonempty (CofiniteTopology ℝ) := condition1796
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TotallyDisconnectedSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact124 («conditional_rule.sum-totally-disconnected» (X := (ℕ → ℕ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TotallySeparatedSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact126 («conditional_rule.sum-totally-separated» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(ZeroDimensionalSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact127 («conditional_rule.sum-zero-dimensional» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.ScatteredSpace (sp79)) :=
  propLogic68 _ _ _ fact1172 («conditional_rule.sum-scattered» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(DiscreteTopology (sp79)) :=
  propLogic68 _ _ _ fact1174 («conditional_rule.sum-discrete» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(TopologicalSpace.MetrizableSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact91 («conditional_rule.sum-metrizable» (X := (ℕ → ℕ)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp79)) :=
  propLogic93 _ _ _ Shared01.fact92 («conditional_rule.sum-completely-metrizable» (X := (ℕ → ℕ)) (Y
    := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : TopologyByExample.CountablyMetacompactSpace (sp79) :=
  propLogic137 _ _ _ fact1179 Shared01.fact110 («conditional_rule.sum-countably-metacompact» (X :=
    (ℕ → ℕ)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(CompactSpace (sp79)) :=
  propLogic68 _ _ _ fact1181 («conditional_rule.sum-compact» (X := (ℕ → ℕ)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ParacompactSpace (sp79) :=
  propLogic137 _ _ _ fact1147 Shared01.fact119 («conditional_rule.sum-paracompact» (X := (ℕ → ℕ))
    (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(T0Space (sp62)) :=
  propLogic97 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(T1Space (sp62)) :=
  propLogic97 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(T2Space (sp62)) :=
  propLogic97 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(T25Space (sp62)) :=
  propLogic97 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

private theorem fact1822 : WeaklyLocallyCompactSpace TopologyByExample.AlexandroffSquare :=
  propLogic4 _ _ Shared01.fact1 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact»
    (X := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : RegularSpace TopologyByExample.AlexandroffSquare :=
  propLogic5 _ _ _ Shared01.fact6 fact1822 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : RegularSpace (sp62) :=
  propLogic138 _ _ _ fact1823 Shared03.fact821 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : CompletelyRegularSpace (sp62) :=
  propLogic138 _ _ _ Shared01.fact8 Shared01.fact180 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : NormalSpace (sp62) :=
  propLogic138 _ _ _ Shared01.fact23 Shared01.fact220 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact5 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact19 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1829 : Nonempty TopologyByExample.AlexandroffSquare := by
  have h3892 : Nonempty TopologyByExample.AlexandroffSquare := inferInstance
  exact h3892

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(PreconnectedSpace (sp62)) :=
  have _h3893 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h3894 : Nonempty (ℝ × WithTopology Bool ⊤) := condition12
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.AlexandroffSquare))
    (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h3897 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h3898 : Nonempty (ℝ × WithTopology Bool ⊤) := condition12
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact1831 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(LocallyConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact14 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact21 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact22 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact1830 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

private theorem fact1837 : ¬(TopologyByExample.HasCountableDispersionSet (sp62)) :=
  propLogic97 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic1 _ _ fact1837 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h3915 : Nonempty TopologyByExample.AlexandroffSquare := condition1829
  have _h3916 : Nonempty (ℝ × WithTopology Bool ⊤) := condition12
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact31 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact30 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact32 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact34 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact27 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(DiscreteTopology (sp62)) :=
  propLogic100 _ _ _ Shared01.fact15 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact3 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared01.fact4 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic138 _ _ _ Shared01.fact13 Shared01.fact190 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(CompactSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ParacompactSpace (sp62) :=
  propLogic138 _ _ _ Shared01.fact24 Shared01.fact222 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.AlexandroffSquare)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : T0Space (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact81 fact1247
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(T1Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1254 («conditional_rule.wedge-t1» (X := (ℝ))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(T2Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1261 («conditional_rule.wedge-t2» (X := (ℝ))
    (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(T25Space (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1263 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1246 fact1268
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(RegularSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1273 («conditional_rule.wedge-regular» (X :=
    (ℝ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1246 fact1275
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : NormalSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact216 fact1250
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : CompletelyNormalSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact178 fact1278
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1253
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : PreconnectedSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact182 fact1281
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact181 fact1283
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1246 fact1286 («conditional_rule.wedge-arc-connected»
    (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(LocallyConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1288
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1290
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1292
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic8 _ _ _ fact1862 fact1867 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp28)))

private theorem fact1869 : ¬(TopologyByExample.UltraconnectedSpace (sp28)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact73
    («conditional_rule.wedge-ultraconnected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic141 _ _ _ _ fact1862 fact1865 fact1869 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp28)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) :=
  propLogic48 _ _ _ fact1283 fact1267 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1871
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact1873 : ¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic0 _ _ fact1288 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic9 _ _ _ fact1281 fact1873 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1874
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact1261 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1876
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(SecondCountableTopology (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic13 _ _ fact1021 («conditional_rule.open-extension-second-countable» (X :=
    (TopologyByExample.Appert)))

private theorem fact1879 : ¬(IndiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic0 _ _ fact1878 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic9 _ _ _ fact1281 fact1879 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1880
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact79
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(DiscreteTopology (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1246 fact1873 («conditional_rule.wedge-discrete» (X :=
    (ℝ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact1884 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))) :=
  propLogic1 _ _ fact1252 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1246 fact1884 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

private theorem fact1886 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) :=
  propLogic0 _ _ fact1884 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1246 fact1886
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact188 fact1307
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(CompactSpace (sp28)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ParacompactSpace (sp28) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1246 Shared01.fact221 fact1890
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

private theorem fact1892 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone (ℕ →
    ℕ)) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(T0Space (sp43)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(T1Space (sp43)) :=
  propLogic1 _ _ fact1893 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp43)))

private theorem fact1895 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (ℕ → ℕ)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : TopologyByExample.PathPreconnectedSpace (sp43) :=
  propLogic45 _ _ _ fact1892 fact1895 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic24 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(T2Space (sp43)) :=
  propLogic10 _ _ _ fact1896 fact1897 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(T25Space (sp43)) :=
  propLogic1 _ _ fact1898 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic0 _ _ fact1899 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp43)))

private theorem fact1901 : RegularSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic3 _ _ fact1142 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : RegularSpace (sp43) :=
  propLogic45 _ _ _ fact1892 fact1901 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1903 : CompletelyRegularSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic64 _ _ fact1144 («conditional_rule.uniform-cone-completely-regular» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : CompletelyRegularSpace (sp43) :=
  propLogic43 _ _ _ fact1892 fact1903 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1905 : NormalSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic126 _ _ _ fact1148 fact1178
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : NormalSpace (sp43) :=
  propLogic45 _ _ _ fact1892 fact1905 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1907 : PerfectlyNormalSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic26 _ _ fact1150 («conditional_rule.uniform-cone-perfectly-normal» (X := (ℕ → ℕ)))

private theorem fact1908 : CompletelyNormalSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic3 _ _ fact1907 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : CompletelyNormalSpace (sp43) :=
  propLogic43 _ _ _ fact1892 fact1908 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : PerfectlyNormalSpace (sp43) :=
  propLogic45 _ _ _ fact1892 fact1907 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1911 : PreconnectedSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic3 _ _ fact1895 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : PreconnectedSpace (sp43) :=
  propLogic43 _ _ _ fact1892 fact1911 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1913 : ¬(LocallyConnectedSpace (TopologyByExample.UniformCone (ℕ → ℕ))) :=
  propLogic28 _ _ fact1159 («conditional_rule.uniform-cone-locally-connected-reflection» (X := (ℕ →
    ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(LocallyConnectedSpace (sp43)) :=
  propLogic46 _ _ _ fact1892 fact1913 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1915 : ¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone (ℕ → ℕ))) :=
  propLogic28 _ _ fact1161 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic46 _ _ _ fact1892 fact1915
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic24 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1918 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic0 _ _ fact1921 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic1 _ _ fact1898 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic0 _ _ fact1893 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp43)))

private theorem fact1926 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.UniformCone (ℕ → ℕ))) :=
  propLogic107 _ _ fact1181 («conditional_rule.uniform-cone-weakly-locally-compact» (X := (ℕ → ℕ)))

private theorem fact1927 : ¬(WeaklyLocallyCompactSpace (sp43)) :=
  propLogic46 _ _ _ fact1892 fact1926
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(DiscreteTopology (sp43)) :=
  propLogic0 _ _ fact1927 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic0 _ _ fact1898 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic0 _ _ fact1929 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp43)))

private theorem fact1931 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic64 _ _ fact1179 («conditional_rule.uniform-cone-countably-metacompact» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic43 _ _ _ fact1892 fact1931
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1933 : ¬(CompactSpace (TopologyByExample.UniformCone (ℕ → ℕ))) :=
  propLogic28 _ _ fact1181 («conditional_rule.uniform-cone-compact-reflection» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(CompactSpace (sp43)) :=
  propLogic44 _ _ _ fact1892 fact1933 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1935 : ParacompactSpace (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic26 _ _ fact1147 («conditional_rule.uniform-cone-paracompact» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ParacompactSpace (sp43) :=
  propLogic45 _ _ _ fact1892 fact1935 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1937 : T0Space (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic64 _ _ fact1132 («conditional_rule.uniform-cone-t0» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : T0Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact941 fact1937
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1939 : T1Space (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic64 _ _ fact1134 («conditional_rule.uniform-cone-t1» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : T1Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact657 fact1939
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1941 : T2Space (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic3 _ _ fact1136 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : T2Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared01.fact890 fact1941
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1943 : T25Space (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic64 _ _ fact1138 («conditional_rule.uniform-cone-urysohn» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : T25Space (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact666 fact1943
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1945 : TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (ℕ → ℕ)) :=
  propLogic64 _ _ fact1140 («conditional_rule.uniform-cone-functionally-hausdorff» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : TopologyByExample.FunctionallyHausdorffSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact636 fact1945
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : RegularSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared02.fact506 fact1901
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : CompletelyRegularSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1892 Shared02.fact488 fact1903
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : NormalSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact468 fact1905
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : CompletelyNormalSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact429 fact1908
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : PreconnectedSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact437 fact1911
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact455 fact1895
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1954 : TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone (ℕ →
    ℕ)) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := (ℕ → ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact454 fact1954
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 fact1892 fact1913
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

private theorem fact1959 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone (ℕ
    → ℕ))) :=
  have _h4159 : Nonempty (ℕ → ℕ) := condition1155
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (ℕ → ℕ)))

private theorem fact1960 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (ℕ → ℕ))) :=
  propLogic1 _ _ fact1959 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  have _h4162 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition529
  propLogic69 _ _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact437 fact1911 fact1960
    («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact1961 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(DiscreteTopology (sp18)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 fact1892 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 fact1892 Shared03.fact445 fact1931
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(CompactSpace (sp18)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 fact1892 fact1933 («conditional_rule.wedge-compact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ParacompactSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 fact1892 Shared02.fact504 fact1935
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(T0Space (sp42)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(T1Space (sp42)) :=
  propLogic1 _ _ fact1975 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(T2Space (sp42)) :=
  propLogic1 _ _ fact1976 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(T25Space (sp42)) :=
  propLogic1 _ _ fact1977 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic0 _ _ fact1978 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : RegularSpace (sp42) :=
  propLogic45 _ _ _ fact1892 fact1901 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : CompletelyRegularSpace (sp42) :=
  propLogic43 _ _ _ fact1892 fact1903 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : NormalSpace (sp42) :=
  propLogic45 _ _ _ fact1892 fact1905 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : CompletelyNormalSpace (sp42) :=
  propLogic43 _ _ _ fact1892 fact1908 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : PerfectlyNormalSpace (sp42) :=
  propLogic45 _ _ _ fact1892 fact1907 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : PreconnectedSpace (sp42) :=
  propLogic43 _ _ _ fact1892 fact1911 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : TopologyByExample.PathPreconnectedSpace (sp42) :=
  propLogic45 _ _ _ fact1892 fact1895 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : TopologyByExample.ArcConnectedSpace (sp42) :=
  propLogic43 _ _ _ fact1892 fact1954 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic46 _ _ _ fact1892 fact1913 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic46 _ _ _ fact1892 fact1915
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic24 _ _ fact1892 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact1991 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic0 _ _ fact1994 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact1995 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic47 _ _ fact1892 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic0 _ _ fact1975 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp42)))

private theorem fact1999 : ¬(WeaklyLocallyCompactSpace (sp42)) :=
  propLogic46 _ _ _ fact1892 fact1926
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact1999 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic0 _ _ fact1977 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic0 _ _ fact2001 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic43 _ _ _ fact1892 fact1931
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(CompactSpace (sp42)) :=
  propLogic44 _ _ _ fact1892 fact1933 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ParacompactSpace (sp42) :=
  propLogic45 _ _ _ fact1892 fact1935 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.UniformCone (ℕ → ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : T0Space (sp69) :=
  propLogic105 _ _ Shared02.fact37 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : T1Space (sp69) :=
  propLogic105 _ _ Shared02.fact2 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : T2Space (sp69) :=
  propLogic4 _ _ Shared02.fact1 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : T25Space (sp69) :=
  propLogic105 _ _ Shared02.fact39 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : TopologyByExample.FunctionallyHausdorffSpace (sp69) :=
  propLogic105 _ _ Shared02.fact28 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : RegularSpace (sp69) :=
  propLogic4 _ _ Shared02.fact35 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : CompletelyRegularSpace (sp69) :=
  propLogic105 _ _ Shared02.fact21 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : NormalSpace (sp69) :=
  propLogic80 _ _ _ Shared02.fact16 Shared02.fact26
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : PerfectlyNormalSpace (sp69) :=
  propLogic14 _ _ Shared02.fact25 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : CompletelyNormalSpace (sp69) :=
  propLogic3 _ _ fact2014 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : PreconnectedSpace (sp69) :=
  propLogic3 _ _ fact2016 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : TopologyByExample.ArcConnectedSpace (sp69) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(LocallyConnectedSpace (sp69)) :=
  propLogic32 _ _ Shared02.fact32 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(LocallyPathConnectedSpace (sp69)) :=
  propLogic32 _ _ Shared02.fact33
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp69)) :=
  propLogic0 _ _ fact2020 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic105 _ _ Shared02.fact24 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.Appert)))

private theorem fact2023 : ¬(CountablyCompactSpace (sp69)) :=
  propLogic13 _ _ fact1066 («conditional_rule.uniform-cone-countably-compact» (X :=
    (TopologyByExample.Appert)))

private theorem fact2024 : ¬(TopologyByExample.UltraconnectedSpace (sp69)) :=
  propLogic10 _ _ _ fact2022 fact2023 (fun _ _ ↦
    «conditional_rule.ultraconnected-countably-metacompact-implies-countably-compact» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  propLogic11 _ _ _ fact2013 fact2024 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic8 _ _ _ fact2016 fact2025 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic141 _ _ _ _ fact2016 fact2020 fact2024 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp69)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic32 _ _ Shared02.fact13 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(DiscreteTopology (sp69)) :=
  propLogic0 _ _ fact2028 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp69)))

private theorem fact2030 : ¬(Subsingleton (sp69)) :=
  propLogic1 _ _ fact2029 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic48 _ _ _ fact2016 fact2030 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic9 _ _ _ fact2017 fact2029 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic1 _ _ fact2032 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp69)))

private theorem fact2034 : ¬(SecondCountableTopology (sp69)) :=
  propLogic32 _ _ fact1021 («conditional_rule.uniform-cone-second-countable-reflection» (X :=
    (TopologyByExample.Appert)))

private theorem fact2035 : ¬(IndiscreteTopology (sp69)) :=
  propLogic0 _ _ fact2034 (fun _ ↦ «conditional_rule.indiscrete-implies-second-countable» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic9 _ _ _ fact2017 fact2035 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic8 _ _ _ fact2007 fact2032 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic32 _ _ Shared02.fact14 («conditional_rule.uniform-cone-completely-metrizable-reflection»
    (X := (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(CompactSpace (sp69)) :=
  propLogic32 _ _ Shared02.fact9 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ParacompactSpace (sp69) :=
  propLogic14 _ _ Shared02.fact34 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.Appert)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(T0Space (sp14)) :=
  propLogic97 _ _ _ Shared02.fact367 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(T1Space (sp14)) :=
  propLogic97 _ _ _ Shared02.fact368 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(T2Space (sp14)) :=
  propLogic97 _ _ _ Shared02.fact369 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(T25Space (sp14)) :=
  propLogic97 _ _ _ Shared02.fact370 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic97 _ _ _ Shared02.fact371 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : RegularSpace (sp40) :=
  propLogic81 _ _ _ Shared02.fact121 Shared02.fact129
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : RegularSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact129 fact2046 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : CompletelyRegularSpace (sp40) :=
  propLogic61 _ _ _ Shared02.fact121 Shared02.fact112
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : CompletelyRegularSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact112 fact2048 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : NormalSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact109 Shared02.fact374 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : CompletelyNormalSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact106 Shared02.fact363 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : PerfectlyNormalSpace (sp40) :=
  propLogic81 _ _ _ Shared02.fact121 Shared02.fact105
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : PerfectlyNormalSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact105 fact2052 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

private theorem condition2054 : Nonempty (sp40) := by
  have h4350 : Nonempty (sp40) := inferInstance
  exact h4350

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(PreconnectedSpace (sp14)) :=
  have _h4349 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h4351 : Nonempty (sp40) := condition2054
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  have _h4354 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h4355 : Nonempty (sp40) := condition2054
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic0 _ _ fact2056 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : LocallyConnectedSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact123 Shared02.fact360 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  propLogic0 _ _ fact2055 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic8 _ _ _ fact2058 fact2056 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  have _h4370 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  have _h4371 : Nonempty (sp40) := condition2054
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic97 _ _ _ Shared02.fact377 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(DiscreteTopology (sp14)) :=
  propLogic100 _ _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic97 _ _ _ Shared02.fact373 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact115 Shared02.fact364
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(CompactSpace (sp14)) :=
  propLogic100 _ _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ParacompactSpace (sp14) :=
  propLogic138 _ _ _ Shared02.fact107 Shared02.fact375 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : T0Space (sp6) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact122 fact1416
    («conditional_rule.wedge-t0» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(T1Space (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact1418 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(T2Space (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact1420 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(T25Space (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact1422 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact1415 fact1424
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(RegularSpace (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact1426 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic122 _ _ _ _ _ Shared02.fact121 fact1415 fact1428
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : NormalSpace (sp6) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact109 fact1430
    («conditional_rule.wedge-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : CompletelyNormalSpace (sp6) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact106 fact1432
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(PerfectlyNormalSpace (sp50)) :=
  have _h4415 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact2084
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : PreconnectedSpace (sp6) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact113 fact1435
    («conditional_rule.wedge-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : LocallyConnectedSpace (sp6) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact123 fact1441
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact130
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic8 _ _ _ fact2089 fact2092 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic8 _ _ _ fact2089 fact2087 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp50)) :=
  have _h4438 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact2095
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact131
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact132
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact135
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y
    := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic124 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact117
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(DiscreteTopology (sp6)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact118
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(TopologicalSpace.MetrizableSpace (sp50)) :=
  have _h4453 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic125 _ _ _ _ _ Shared02.fact121 fact1415 fact2102 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact103
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic121 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact115 fact1461
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(CompactSpace (sp6)) :=
  propLogic150 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact102
    («conditional_rule.wedge-compact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ParacompactSpace (sp50) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ParacompactSpace (sp6) :=
  propLogic123 _ _ _ _ _ Shared02.fact121 fact1415 Shared02.fact107 fact2107
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.BernsteinPlane.carrier)) (Y :=
    (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : PreconnectedSpace (sp40) :=
  propLogic61 _ _ _ Shared02.fact121 Shared02.fact113
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  propLogic84 _ _ _ Shared02.fact121 Shared02.fact98
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic120 _ _ _ Shared02.fact121 Shared02.fact99
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic24 _ _ Shared02.fact121 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact2112 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic47 _ _ Shared02.fact121
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : T0Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact81 fact1416
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(T1Space (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact1418 («conditional_rule.wedge-t1» (X := (ℝ))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(T2Space (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact1420 («conditional_rule.wedge-t2» (X := (ℝ))
    (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(T25Space (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact1422 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1415 fact1424
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(RegularSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact1426 («conditional_rule.wedge-regular» (X :=
    (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1415 fact1428
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : NormalSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact216 fact1430
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : CompletelyNormalSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact178 fact1432
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2084
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : PreconnectedSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact182 fact1435
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact181 fact1437
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1415 fact1439 («conditional_rule.wedge-arc-connected»
    (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : LocallyConnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact207 fact1441
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact1443
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact1445
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic8 _ _ _ fact2126 fact2131 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic8 _ _ _ fact2128 fact2129 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2095
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TotallyDisconnectedSpace (sp50)) :=
  have _h4520 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2135
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ¬(TotallySeparatedSpace (sp50)) :=
  have _h4525 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2137
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(ZeroDimensionalSpace (sp50)) :=
  have _h4530 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2139
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologyByExample.ScatteredSpace (sp50)) :=
  propLogic13 _ _ Shared02.fact117 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2141 («conditional_rule.wedge-scattered» (X
    := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(DiscreteTopology (sp50)) :=
  have _h4539 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(DiscreteTopology (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1415 fact2143 («conditional_rule.wedge-discrete» (X :=
    (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1415 fact2102 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp50)) :=
  have _h4546 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition299
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1415 fact2146
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact188 fact1461
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(CompactSpace (sp19)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ParacompactSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1415 Shared01.fact221 fact2107
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp50)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : TopologyByExample.HasClosedPoint (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(T0Space (sp21)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(T1Space (sp21)) :=
  propLogic1 _ _ fact2152 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : TopologyByExample.PathPreconnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic45 _ _ _ fact2151 fact2154 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic24 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(T2Space (sp21)) :=
  propLogic10 _ _ _ fact2155 fact2156 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(T25Space (sp21)) :=
  propLogic1 _ _ fact2157 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic0 _ _ fact2158 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : RegularSpace (sp54) :=
  propLogic4 _ _ Shared02.fact129 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : RegularSpace (sp21) :=
  propLogic45 _ _ _ fact2151 fact2160 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : CompletelyRegularSpace (sp54) :=
  propLogic105 _ _ Shared02.fact112 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : CompletelyRegularSpace (sp21) :=
  propLogic43 _ _ _ fact2151 fact2162 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : NormalSpace (sp54) :=
  propLogic80 _ _ _ Shared02.fact109 Shared02.fact114
    («conditional_rule.uniform-cone-normal-countably-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : NormalSpace (sp21) :=
  propLogic45 _ _ _ fact2151 fact2164 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : PerfectlyNormalSpace (sp54) :=
  propLogic14 _ _ Shared02.fact105 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : CompletelyNormalSpace (sp54) :=
  propLogic3 _ _ fact2166 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : CompletelyNormalSpace (sp21) :=
  propLogic43 _ _ _ fact2151 fact2167 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : PerfectlyNormalSpace (sp21) :=
  propLogic45 _ _ _ fact2151 fact2166 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : PreconnectedSpace (sp54) :=
  propLogic3 _ _ fact2154 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : PreconnectedSpace (sp21) :=
  propLogic43 _ _ _ fact2151 fact2170 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : LocallyConnectedSpace (sp54) :=
  propLogic4 _ _ Shared02.fact123 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : LocallyConnectedSpace (sp21) :=
  propLogic45 _ _ _ fact2151 fact2172 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic32 _ _ Shared02.fact127
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact2151 fact2174
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic24 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact2177 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic0 _ _ fact2180 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic1 _ _ fact2157 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic0 _ _ fact2152 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(WeaklyLocallyCompactSpace (sp54)) :=
  propLogic107 _ _ Shared02.fact102 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

private theorem fact2186 : ¬(WeaklyLocallyCompactSpace (sp21)) :=
  propLogic46 _ _ _ fact2151 fact2185
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(DiscreteTopology (sp21)) :=
  propLogic0 _ _ fact2186 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic0 _ _ fact2157 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic8 _ _ _ fact2173 fact2175 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic105 _ _ Shared02.fact115 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic43 _ _ _ fact2151 fact2190
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(CompactSpace (sp54)) :=
  propLogic32 _ _ Shared02.fact102 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(CompactSpace (sp21)) :=
  propLogic44 _ _ _ fact2151 fact2192 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ParacompactSpace (sp54) :=
  propLogic14 _ _ Shared02.fact107 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ParacompactSpace (sp21) :=
  propLogic45 _ _ _ fact2151 fact2194 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(T0Space (sp20)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(T1Space (sp20)) :=
  propLogic1 _ _ fact2196 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(T2Space (sp20)) :=
  propLogic1 _ _ fact2197 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(T25Space (sp20)) :=
  propLogic1 _ _ fact2198 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic0 _ _ fact2199 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : RegularSpace (sp20) :=
  propLogic45 _ _ _ fact2151 fact2160 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : CompletelyRegularSpace (sp20) :=
  propLogic43 _ _ _ fact2151 fact2162 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : NormalSpace (sp20) :=
  propLogic45 _ _ _ fact2151 fact2164 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : CompletelyNormalSpace (sp20) :=
  propLogic43 _ _ _ fact2151 fact2167 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : PerfectlyNormalSpace (sp20) :=
  propLogic45 _ _ _ fact2151 fact2166 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : PreconnectedSpace (sp20) :=
  propLogic43 _ _ _ fact2151 fact2170 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : TopologyByExample.PathPreconnectedSpace (sp20) :=
  propLogic45 _ _ _ fact2151 fact2154 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologyByExample.ArcConnectedSpace (sp54) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : TopologyByExample.ArcConnectedSpace (sp20) :=
  propLogic43 _ _ _ fact2151 fact2208 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : LocallyConnectedSpace (sp20) :=
  propLogic45 _ _ _ fact2151 fact2172 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact2151 fact2174
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic24 _ _ fact2151 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact2213 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic0 _ _ fact2216 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic1 _ _ fact2217 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic47 _ _ fact2151 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic0 _ _ fact2196 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp20)))

private theorem fact2221 : ¬(WeaklyLocallyCompactSpace (sp20)) :=
  propLogic46 _ _ _ fact2151 fact2185
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(DiscreteTopology (sp20)) :=
  propLogic0 _ _ fact2221 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic0 _ _ fact2198 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic8 _ _ _ fact2210 fact2211 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic43 _ _ _ fact2151 fact2190
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(CompactSpace (sp20)) :=
  propLogic44 _ _ _ fact2151 fact2192 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ParacompactSpace (sp20) :=
  propLogic45 _ _ _ fact2151 fact2194 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : T0Space (sp78) :=
  propLogic138 _ _ _ Shared02.fact37 Shared03.fact784 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : T1Space (sp78) :=
  propLogic138 _ _ _ Shared02.fact2 Shared03.fact760 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : T2Space (sp78) :=
  propLogic138 _ _ _ Shared02.fact1 Shared03.fact759 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : T25Space (sp78) :=
  propLogic138 _ _ _ Shared02.fact39 Shared03.fact1060 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : TopologyByExample.FunctionallyHausdorffSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact28 Shared03.fact1057
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : RegularSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact35 Shared03.fact780 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : CompletelyRegularSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact21 Shared03.fact782 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : NormalSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact16 Shared03.fact779 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : CompletelyNormalSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact15 Shared03.fact1052 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : PerfectlyNormalSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact25 Shared03.fact1051 («conditional_rule.sum-perfectly-normal» (X
    := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : TotallyDisconnectedSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact19 Shared03.fact786 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(DiscreteTopology (sp78)) :=
  propLogic100 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(PreconnectedSpace (sp78)) :=
  propLogic38 _ _ _ fact2238 fact2239 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(TopologyByExample.PathPreconnectedSpace (sp78)) :=
  propLogic1 _ _ fact2240 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp78)))

private theorem fact2242 : Countable (sp78) :=
  propLogic138 _ _ _ Shared02.fact17 Shared03.fact777 («conditional_rule.sum-countable» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

private theorem fact2243 : ¬(Subsingleton (sp78)) :=
  propLogic1 _ _ fact2239 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  propLogic12 _ _ _ fact2242 fact2243 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(LocallyConnectedSpace (sp78)) :=
  propLogic100 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(LocallyPathConnectedSpace (sp78)) :=
  propLogic100 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp78)) :=
  propLogic100 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(TopologyByExample.BiconnectedSpace (sp78)) :=
  propLogic0 _ _ fact2240 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
  propLogic1 _ _ fact2248 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(TopologyByExample.StronglyConnectedSpace (sp78)) :=
  propLogic169 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : TopologyByExample.TotallyPathDisconnectedSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact38 Shared03.fact1059
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : TotallySeparatedSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact0 Shared03.fact785 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ZeroDimensionalSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact20 Shared03.fact783 («conditional_rule.sum-zero-dimensional» (X
    := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologyByExample.ScatteredSpace (sp78)) :=
  propLogic97 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic100 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic100 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact24 Shared03.fact1054
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(CompactSpace (sp78)) :=
  propLogic100 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ParacompactSpace (sp78) :=
  propLogic138 _ _ _ Shared02.fact34 Shared03.fact778 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (ℚ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : T0Space (sp63) :=
  propLogic138 _ _ _ Shared02.fact37 Shared03.fact1029 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(T1Space (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1041 («conditional_rule.sum-t1» (X := (TopologyByExample.Appert))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(T2Space (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1042 («conditional_rule.sum-t2» (X := (TopologyByExample.Appert))
    (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(T25Space (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1046 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(RegularSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1018 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(CompletelyRegularSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1019 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : NormalSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact16 Shared03.fact1037 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1012 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1013 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact2270 : Countable (sp63) :=
  propLogic138 _ _ _ Shared02.fact17 Shared03.fact1016 («conditional_rule.sum-countable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  propLogic169 _ _ _ Shared02.fact36 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(PreconnectedSpace (sp63)) :=
  propLogic8 _ _ _ fact2270 fact2271 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : TopologyByExample.ScatteredSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact30 Shared03.fact1006 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  propLogic8 _ _ _ fact2273 fact2271 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact2274 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact32 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact33 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact31 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic8 _ _ _ fact2273 fact2271 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ParacompactSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact34 Shared03.fact1038 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(CompactSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact9 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic174 _ _ _ _ fact2280 fact2273 fact2281 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1044 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1043 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1045 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic97 _ _ _ Shared03.fact1048 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(DiscreteTopology (sp63)) :=
  propLogic100 _ _ _ Shared02.fact4 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact13 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact14 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact24 Shared03.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : T0Space (sp35) :=
  propLogic138 _ _ _ Shared02.fact37 fact1247 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(T1Space (sp35)) :=
  propLogic97 _ _ _ fact1254 («conditional_rule.sum-t1» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(T2Space (sp35)) :=
  propLogic97 _ _ _ fact1261 («conditional_rule.sum-t2» (X := (TopologyByExample.Appert)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(T25Space (sp35)) :=
  propLogic97 _ _ _ fact1263 («conditional_rule.sum-urysohn» (X := (TopologyByExample.Appert)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic97 _ _ _ fact1268 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(RegularSpace (sp35)) :=
  propLogic97 _ _ _ fact1273 («conditional_rule.sum-regular» (X := (TopologyByExample.Appert)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic97 _ _ _ fact1275 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : NormalSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact16 fact1250 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : CompletelyNormalSpace (sp35) :=
  propLogic138 _ _ _ Shared02.fact15 fact1278 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Appert)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00
