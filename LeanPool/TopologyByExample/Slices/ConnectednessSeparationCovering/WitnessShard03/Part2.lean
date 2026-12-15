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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard03.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : PreconnectedSpace (sp15) :=
  propLogic109 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact102 fact25
    («conditional_rule.wedge-connected» (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact29 («conditional_rule.wedge-path-connected» (X
    := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact32 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact34 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact36
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact773
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : TopologyByExample.HasDispersionPoint (sp15) :=
  propLogic211 _ _ _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact106 fact0 Shared03.fact84 fact27
    («conditional_rule.wedge-dispersion-t1-t1» (X := (TopologyByExample.DispersionCantorChain)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : TopologyByExample.BiconnectedSpace (sp15) :=
  propLogic3 _ _ fact1063 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : TopologyByExample.StronglyConnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact91 fact11
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : TopologyByExample.TotallyPathDisconnectedSpace (sp15) :=
  propLogic113 _ _ _ _ _ Shared03.fact108 fact2 Shared03.fact113 fact28
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact743
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.DispersionCantorChain))
    (Y := (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact745 («conditional_rule.wedge-totally-separated»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact747 («conditional_rule.wedge-zero-dimensional»
    (X := (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact749 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(DiscreteTopology (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact751 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact263 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact270
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact21
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(CompactSpace (sp15)) :=
  propLogic173 _ _ _ _ _ Shared03.fact108 fact2 fact54 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(ParacompactSpace (sp15)) :=
  propLogic112 _ _ _ _ _ Shared03.fact108 fact2 fact56 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.DispersionCantorChain)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : PreconnectedSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
  propLogic3 _ _ fact117 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic12 _ _ _ fact133 fact134 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic7 _ _ _ fact103 fact1078 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(DiscreteTopology TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic66 _ _ _ fact1077 fact134 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic9 _ _ _ fact133 fact1080 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM :=
  propLogic36 _ _ _ fact104 fact133 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : ¬(TotallyDisconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic9 _ _ _ fact1077 fact134 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TotallySeparatedSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic0 _ _ fact109 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(ZeroDimensionalSpace TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic48 _ _ _ fact105 fact1084 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.S1ClusterCT2NonUrysohnNonCM) :=
  propLogic8 _ _ _ fact104 fact1083 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnNonCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : T0Space (sp46) :=
  propLogic138 _ _ _ Shared02.fact239 Shared02.fact665 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : T1Space (sp46) :=
  propLogic138 _ _ _ Shared02.fact219 Shared02.fact664 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : T2Space (sp46) :=
  propLogic138 _ _ _ Shared02.fact217 Shared02.fact663 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : T25Space (sp46) :=
  propLogic138 _ _ _ Shared02.fact241 Shared02.fact677 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : TopologyByExample.FunctionallyHausdorffSpace (sp46) :=
  propLogic138 _ _ _ Shared02.fact228 Shared02.fact666
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : RegularSpace (sp46) :=
  propLogic138 _ _ _ Shared02.fact234 Shared02.fact670 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : CompletelyRegularSpace (sp46) :=
  propLogic138 _ _ _ Shared02.fact221 Shared02.fact658 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(NormalSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact655 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact656 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact669 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1097 : Nonempty TopologyByExample.CompleteErdos := by
  have h2206 : Nonempty TopologyByExample.CompleteErdos := inferInstance
  exact h2206

private theorem condition1098 : Nonempty TopologyByExample.NaturalsContinuumPower := by
  have h2208 : Nonempty TopologyByExample.NaturalsContinuumPower := inferInstance
  exact h2208

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(PreconnectedSpace (sp46)) :=
  have _h2207 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h2209 : Nonempty TopologyByExample.NaturalsContinuumPower := condition1098
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h2212 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h2213 : Nonempty TopologyByExample.NaturalsContinuumPower := condition1098
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1100 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic100 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic100 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic100 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact1099 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact1105 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h2228 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h2229 : Nonempty TopologyByExample.NaturalsContinuumPower := condition1098
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : TopologyByExample.TotallyPathDisconnectedSpace (sp46) :=
  propLogic138 _ _ _ Shared02.fact240 Shared02.fact676
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : TotallyDisconnectedSpace (sp46) :=
  propLogic138 _ _ _ Shared02.fact222 Shared02.fact675 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : TotallySeparatedSpace (sp46) :=
  propLogic138 _ _ _ Shared02.fact216 Shared02.fact674 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic100 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic100 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(DiscreteTopology (sp46)) :=
  propLogic100 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact652 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact653 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(TopologyByExample.CountablyMetacompactSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact659 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(CompactSpace (sp46)) :=
  propLogic100 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(ParacompactSpace (sp46)) :=
  propLogic97 _ _ _ Shared02.fact668 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : T0Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact239 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : T1Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact219 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : T2Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact217 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : T25Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact241 Shared02.fact1131 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : TopologyByExample.FunctionallyHausdorffSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact228 Shared02.fact1116
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : RegularSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact234 Shared02.fact1124 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : CompletelyRegularSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact221 Shared02.fact1107 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : NormalSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact218 Shared02.fact1104 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem condition1129 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h2275 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h2275

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(PreconnectedSpace (sp53)) :=
  have _h2274 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h2276 : Nonempty TopologyByExample.RudinDowker.Space := condition1129
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h2279 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h2280 : Nonempty TopologyByExample.RudinDowker.Space := condition1129
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact1131 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact1130 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact1136 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h2295 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h2296 : Nonempty TopologyByExample.RudinDowker.Space := condition1129
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : TopologyByExample.TotallyPathDisconnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact240 Shared02.fact1121
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : TotallyDisconnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact222 Shared02.fact1130
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : TotallySeparatedSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact216 Shared02.fact1129 («conditional_rule.sum-totally-separated»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(DiscreteTopology (sp53)) :=
  propLogic100 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1102 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(TopologyByExample.CountablyMetacompactSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(CompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(ParacompactSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem fact1150 : T0Space (TopologyByExample.ClosedExtension (ℕ)) :=
  propLogic26 _ _ Shared02.fact261 («conditional_rule.closed-extension-t0» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : T0Space (sp72) :=
  propLogic137 _ _ _ Shared02.fact261 fact1150 («conditional_rule.sum-t0» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1152 : Nonempty ℕ := by
  have h2327 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h2327
  have h2326 : Nonempty ℕ := (by
    let X := ℕ
    let h_infinite := h2327
    exact (inferInstance))
  exact h2326

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(T1Space (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2328 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(T1Space (sp72)) :=
  propLogic93 _ _ _ fact1153 («conditional_rule.sum-t1» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(T2Space (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2333 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(T2Space (sp72)) :=
  propLogic93 _ _ _ fact1155 («conditional_rule.sum-t2» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(T25Space (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic1 _ _ fact1155 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(T25Space (sp72)) :=
  propLogic93 _ _ _ fact1157 («conditional_rule.sum-urysohn» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1159 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic0 _ _ fact1157 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp72)) :=
  propLogic93 _ _ _ fact1159 («conditional_rule.sum-functionally-hausdorff» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1161 : ¬(RegularSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2346 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(RegularSpace (sp72)) :=
  propLogic93 _ _ _ fact1161 («conditional_rule.sum-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1163 : ¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic0 _ _ fact1161 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(CompletelyRegularSpace (sp72)) :=
  propLogic93 _ _ _ fact1163 («conditional_rule.sum-completely-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1165 : PreirreducibleSpace (TopologyByExample.ClosedExtension (ℕ)) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := (ℕ)))

private theorem fact1166 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ)) :=
  propLogic4 _ _ fact1165 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1167 : ¬(TopologyByExample.UltraconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic23 _ _ Shared02.fact278 («conditional_rule.closed-extension-ultraconnected» (X := (ℕ)))

private theorem fact1168 : ¬(NormalSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic8 _ _ _ fact1166 fact1167 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(NormalSpace (sp72)) :=
  propLogic93 _ _ _ fact1168 («conditional_rule.sum-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1170 : ¬(TopologyByExample.HereditarilyConnectedSpace ℕ) :=
  propLogic10 _ _ _ Shared03.fact686 Shared03.fact671 (fun _ _ ↦
    «conditional_rule.hereditarily-connected-fully-t4-implies-compact» (X := (ℕ)))

private theorem fact1171 : ¬(TopologyByExample.HereditarilyConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic23 _ _ fact1170 («conditional_rule.closed-extension-hereditarily-connected» (X := (ℕ)))

private theorem fact1172 : ¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic2 _ _ _ fact1165 fact1171 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(CompletelyNormalSpace (sp72)) :=
  propLogic93 _ _ _ fact1172 («conditional_rule.sum-completely-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1174 : ¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2373 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic93 _ _ _ fact1174 («conditional_rule.sum-perfectly-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1176 : ExtremallyDisconnected (TopologyByExample.ClosedExtension (ℕ)) :=
  propLogic3 _ _ fact1165 (fun _ ↦
    «conditional_rule.hyperconnected-implies-extremally-disconnected» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1177 : ExtremallyDisconnected (sp72) :=
  propLogic137 _ _ _ Shared02.fact260 fact1176 («conditional_rule.sum-extremally-disconnected» (X
    := (ℕ)) (Y := (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1178 : ¬(PreirreducibleSpace (sp72)) :=
  propLogic176 _ _ _ Shared02.fact263 («conditional_rule.sum-hyperconnected-summands» (X := (ℕ)) (Y
    := (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(PreconnectedSpace (sp72)) :=
  propLogic12 _ _ _ fact1177 fact1178 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (ℕ)) :=
  propLogic26 _ _ Shared02.fact243 («conditional_rule.closed-extension-scattered» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : TopologyByExample.ScatteredSpace (sp72) :=
  propLogic137 _ _ _ Shared02.fact243 fact1180 («conditional_rule.sum-scattered» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  propLogic176 _ _ _ Shared03.fact707 («conditional_rule.sum-strongly-connected-summands» (X :=
    (ℕ)) (Y := (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  propLogic8 _ _ _ fact1181 fact1182 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact1183 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

private theorem fact1185 : LocallyPathConnectedSpace (TopologyByExample.ClosedExtension (ℕ)) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := (ℕ)))

private theorem fact1186 : LocallyConnectedSpace (TopologyByExample.ClosedExtension (ℕ)) :=
  propLogic3 _ _ fact1185 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : LocallyConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared02.fact265 fact1186 («conditional_rule.sum-locally-connected» (X := (ℕ))
    (Y := (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : LocallyPathConnectedSpace (sp72) :=
  propLogic137 _ _ _ Shared02.fact266 fact1185 («conditional_rule.sum-locally-path-connected» (X :=
    (ℕ)) (Y := (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1189 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2404 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic93 _ _ _ fact1189 («conditional_rule.sum-locally-arc-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic8 _ _ _ fact1187 fact1182 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic8 _ _ _ fact1187 fact1182 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp72)))

private theorem fact1193 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic1 _ _ fact1153 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp72)) :=
  propLogic93 _ _ _ fact1193 («conditional_rule.sum-totally-path-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1195 : ¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2417 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TotallyDisconnectedSpace (sp72)) :=
  propLogic93 _ _ _ fact1195 («conditional_rule.sum-totally-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1197 : ¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2422 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TotallySeparatedSpace (sp72)) :=
  propLogic93 _ _ _ fact1197 («conditional_rule.sum-totally-separated» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1199 : ¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  have _h2427 : Nonempty ℕ := condition1152
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(ZeroDimensionalSpace (sp72)) :=
  propLogic93 _ _ _ fact1199 («conditional_rule.sum-zero-dimensional» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1201 : ¬(DiscreteTopology (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic0 _ _ fact1199 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(DiscreteTopology (sp72)) :=
  propLogic93 _ _ _ fact1201 («conditional_rule.sum-discrete» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1203 : ¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (ℕ))) :=
  propLogic0 _ _ fact1155 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic93 _ _ _ fact1203 («conditional_rule.sum-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1205 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic0 _ _ fact1203 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic93 _ _ _ fact1205 («conditional_rule.sum-completely-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1207 : TopologyByExample.HasIsolatedPoint (TopologyByExample.ClosedExtension
    (ℕ)) :=
  propLogic25 _ («conditional_rule.closed-extension-isolated-point» (X := (ℕ)))

private theorem fact1208 : ¬ IsMeagre (Set.univ : Set (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic4 _ _ fact1207 (fun _ ↦ «conditional_rule.isolated-point-implies-second-category» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1209 : ¬(CountablyCompactSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic23 _ _ Shared02.fact256 («conditional_rule.closed-extension-countably-compact» (X :=
    (ℕ)))

private theorem fact1210 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic75 _ _ _ _ fact1208 fact1165 fact1209 (fun h1 _ _ ↦
    «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X
    := (TopologyByExample.ClosedExtension (ℕ))) (h1 := h1))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(TopologyByExample.CountablyMetacompactSpace (sp72)) :=
  propLogic93 _ _ _ fact1210 («conditional_rule.sum-countably-metacompact» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1212 : ¬(CompactSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic23 _ _ Shared03.fact671 («conditional_rule.closed-extension-compact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(CompactSpace (sp72)) :=
  propLogic93 _ _ _ fact1212 («conditional_rule.sum-compact» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

private theorem fact1214 : TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (ℕ)) :=
  propLogic64 _ _ Shared02.fact276 («conditional_rule.closed-extension-dispersion-point» (X := (ℕ)))

private theorem fact1215 : ¬(ParacompactSpace (TopologyByExample.ClosedExtension (ℕ))) :=
  propLogic168 _ _ _ _ fact1180 fact1214 fact1212 (fun _ _ _ ↦
    «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(ParacompactSpace (sp72)) :=
  propLogic93 _ _ _ fact1215 («conditional_rule.sum-paracompact» (X := (ℕ)) (Y :=
    (TopologyByExample.ClosedExtension (ℕ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : T0Space (sp64) :=
  propLogic137 _ _ _ Shared01.fact1119 fact825 («conditional_rule.sum-t0» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : T1Space (sp64) :=
  propLogic137 _ _ _ Shared01.fact1105 fact824 («conditional_rule.sum-t1» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : T2Space (sp64) :=
  propLogic137 _ _ _ Shared01.fact1104 fact830 («conditional_rule.sum-t2» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : T25Space (sp64) :=
  propLogic137 _ _ _ Shared01.fact1123 fact829 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : TopologyByExample.FunctionallyHausdorffSpace (sp64) :=
  propLogic137 _ _ _ Shared01.fact1103 fact828 («conditional_rule.sum-functionally-hausdorff» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : RegularSpace (sp64) :=
  propLogic137 _ _ _ Shared01.fact1091 fact834 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(CompletelyRegularSpace (sp64)) :=
  propLogic93 _ _ _ fact836 («conditional_rule.sum-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(NormalSpace (sp64)) :=
  propLogic93 _ _ _ fact839 («conditional_rule.sum-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic93 _ _ _ fact841 («conditional_rule.sum-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic93 _ _ _ fact843 («conditional_rule.sum-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem condition1227 : Nonempty unitInterval := by
  have h2483 : Nonempty unitInterval := inferInstance
  exact h2483

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(PreconnectedSpace (sp64)) :=
  have _h2484 : Nonempty unitInterval := condition1227
  have _h2485 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h2488 : Nonempty unitInterval := condition1227
  have _h2489 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1229 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : LocallyConnectedSpace (sp64) :=
  propLogic137 _ _ _ Shared01.fact1109 fact850 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic93 _ _ _ fact854 («conditional_rule.sum-locally-path-connected» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic93 _ _ _ fact856 («conditional_rule.sum-locally-arc-connected» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact1228 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  propLogic68 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic12 _ _ _ fact1218 fact1235 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h2506 : Nonempty unitInterval := condition1227
  have _h2507 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic93 _ _ _ fact863 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic93 _ _ _ fact865 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic93 _ _ _ fact867 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic93 _ _ _ fact869 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(DiscreteTopology (sp64)) :=
  propLogic93 _ _ _ fact853 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic93 _ _ _ fact873 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic93 _ _ _ fact875 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace :=
    TopologyByExample.DeletedCorkscrewBernsteinSpace.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic137 _ _ _ Shared01.fact1098 fact1245 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(CompactSpace (sp64)) :=
  propLogic93 _ _ _ fact878 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(ParacompactSpace (sp64)) :=
  propLogic93 _ _ _ fact872 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : T0Space (sp52) :=
  propLogic137 _ _ _ Shared00.fact133 fact399 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : T1Space (sp52) :=
  propLogic137 _ _ _ Shared03.fact411 fact395 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : T2Space (sp52) :=
  propLogic137 _ _ _ Shared03.fact410 fact394 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : T25Space (sp52) :=
  propLogic137 _ _ _ Shared00.fact682 fact475 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : TopologyByExample.FunctionallyHausdorffSpace (sp52) :=
  propLogic137 _ _ _ Shared00.fact673 fact480 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : RegularSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact921 fact474 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : CompletelyRegularSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact922 fact479 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : NormalSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact469 fact423 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(CompletelyNormalSpace TopologyByExample.ConeLexicographicSquare) :=
    TopologyByExample.ConeLexicographicSquare.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic93 _ _ _ fact1257 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(PerfectlyNormalSpace TopologyByExample.ConeLexicographicSquare) :=
  propLogic1 _ _ fact1257 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic93 _ _ _ fact1259 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

private theorem condition1261 : Nonempty TopologyByExample.LongLine := by
  have h2552 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h2552

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(PreconnectedSpace (sp52)) :=
  have _h2553 : Nonempty TopologyByExample.LongLine := condition1261
  have _h2554 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h2557 : Nonempty TopologyByExample.LongLine := condition1261
  have _h2558 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.LongLine)) (Y
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact1263 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : LocallyConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact420 fact441 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic93 _ _ _ fact444 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic93 _ _ _ fact447 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact1262 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic93 _ _ _ fact556 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic12 _ _ _ fact1250 fact1269 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h2575 : Nonempty TopologyByExample.LongLine := condition1261
  have _h2576 : Nonempty TopologyByExample.ConeLexicographicSquare := condition396
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.LongLine))
    (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(ZeroDimensionalSpace TopologyByExample.ConeLexicographicSquare) :=
  propLogic9 _ _ _ fact441 fact444 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(TotallyDisconnectedSpace TopologyByExample.ConeLexicographicSquare) :=
  propLogic212 _ _ _ _ fact394 fact473 fact1272 (fun _ _ _ ↦
    «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic93 _ _ _ fact1273 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TotallySeparatedSpace TopologyByExample.ConeLexicographicSquare) :=
  propLogic1 _ _ fact1273 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic93 _ _ _ fact1275 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic93 _ _ _ fact1272 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ParacompactSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic4 _ _ fact422 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic213 _ _ _ _ fact1278 fact394 fact1272 (fun _ _ _ ↦
    «conditional_rule.paracompact-t2-scattered-implies-zero-dimensional» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic93 _ _ _ fact1279 («conditional_rule.sum-scattered» (X := (TopologyByExample.LongLine))
    (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(DiscreteTopology TopologyByExample.ConeLexicographicSquare) :=
  propLogic0 _ _ fact1272 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(DiscreteTopology (sp52)) :=
  propLogic93 _ _ _ fact1281 («conditional_rule.sum-discrete» (X := (TopologyByExample.LongLine))
    (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic0 _ _ fact1259 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic93 _ _ _ fact1283 («conditional_rule.sum-metrizable» (X := (TopologyByExample.LongLine))
    (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ConeLexicographicSquare) :=
  propLogic8 _ _ _ fact441 fact444 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic93 _ _ _ fact1285 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

private theorem fact1287 : CountablyCompactSpace TopologyByExample.ConeLexicographicSquare :=
  propLogic4 _ _ fact422 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

private theorem fact1288 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ConeLexicographicSquare :=
  propLogic4 _ _ fact1287 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ConeLexicographicSquare :=
  propLogic3 _ _ fact1288 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : TopologyByExample.CountablyMetacompactSpace (sp52) :=
  propLogic137 _ _ _ Shared03.fact449 fact1289 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(CompactSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact414 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(ParacompactSpace (sp52)) :=
  propLogic68 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : T0Space (sp33) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1119 fact825
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : T1Space (sp33) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1105 fact824
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : T2Space (sp33) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1104 fact830
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : T25Space (sp33) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1123 fact829
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : TopologyByExample.FunctionallyHausdorffSpace (sp33) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1103 fact828
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : RegularSpace (sp33) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1091 fact834
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact881 fact836
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(NormalSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact839 («conditional_rule.wedge-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact881 fact841
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact843
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : PreconnectedSpace (sp33) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1094 fact862
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact894 («conditional_rule.wedge-path-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact881 fact896 («conditional_rule.wedge-arc-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : LocallyConnectedSpace (sp33) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1109 fact850
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact854
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact856
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem condition1309 : Nontrivial TopologyByExample.DeletedCorkscrewBernsteinSpace := by
  have h2653 : Nontrivial TopologyByExample.DeletedCorkscrewBernsteinSpace := inferInstance
  exact h2653

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  have _h2654 : Nontrivial TopologyByExample.DeletedCorkscrewBernsteinSpace := condition1309
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1094 fact862 Shared01.fact1108
    («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact1310 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact905
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact863
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact865
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact867
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact869 («conditional_rule.wedge-scattered» (X
    := (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(DiscreteTopology (sp33)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact881 fact853 («conditional_rule.wedge-discrete» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact873 («conditional_rule.wedge-metrizable» (X
    := (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact881 fact875
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 fact881 Shared01.fact1098 fact1245
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(CompactSpace (sp33)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 fact881 fact878 («conditional_rule.wedge-compact» (X :=
    (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(ParacompactSpace (sp33)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 fact881 fact872 («conditional_rule.wedge-paracompact» (X
    := (unitInterval)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1324 : TopologyByExample.HasClosedPoint (sp41) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(T0Space (sp41)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(T0Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1325 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(T1Space (sp41)) :=
  propLogic1 _ _ fact1325 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(T1Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1327 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : TopologyByExample.PathPreconnectedSpace (sp41) :=
  propLogic81 _ _ _ fact397 fact430 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic24 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(T2Space (sp41)) :=
  propLogic10 _ _ _ fact1329 fact1330 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(T2Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1331 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(T25Space (sp41)) :=
  propLogic1 _ _ fact1331 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(T25Space (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1333 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic0 _ _ fact1333 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1324 fact1335
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : RegularSpace (sp41) :=
  propLogic81 _ _ _ fact397 fact474 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : RegularSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1324 Shared02.fact921 fact1337
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : CompletelyRegularSpace (sp41) :=
  propLogic61 _ _ _ fact397 fact479 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : CompletelyRegularSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1324 Shared02.fact922 fact1339
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : NormalSpace (sp41) :=
  propLogic81 _ _ _ fact397 fact423 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : NormalSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact469 fact1341
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic120 _ _ _ fact397 fact1257 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1324 fact1343
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic84 _ _ _ fact397 fact1259 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1345
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : PreconnectedSpace (sp41) :=
  propLogic61 _ _ _ fact397 fact431 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : PreconnectedSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact439 fact1347
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact438 fact1329
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1324 fact1330 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : LocallyConnectedSpace (sp41) :=
  propLogic81 _ _ _ fact397 fact441 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : LocallyConnectedSpace (sp5) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact420 fact1351
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic84 _ _ _ fact397 fact444
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1353
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1355
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic24 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact1357 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

private theorem condition1359 : Nontrivial TopologyByExample.LongLine := by
  have h2753 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h2753

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h2754 : Nontrivial TopologyByExample.LongLine := condition1359
  propLogic110 _ _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact439 fact1347 fact1358
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact1360 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(TopologyByExample.StronglyConnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1362
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1364
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic0 _ _ fact1364 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1366
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic1 _ _ fact1331 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1368
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1370
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic0 _ _ fact1325 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1372 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(DiscreteTopology (sp41)) :=
  propLogic0 _ _ fact1370 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(DiscreteTopology (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1324 fact1374 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic0 _ _ fact1345 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1324 fact1376 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic8 _ _ _ fact1351 fact1353 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1324 fact1378
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic61 _ _ _ fact397 fact1289
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : TopologyByExample.CountablyMetacompactSpace (sp5) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact449 fact1380
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(CompactSpace (sp5)) :=
  propLogic111 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(ParacompactSpace (sp5)) :=
  propLogic149 _ _ _ _ _ Shared03.fact413 fact1324 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : T0Space (sp42) :=
  propLogic105 _ _ fact825 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : T1Space (sp42) :=
  propLogic105 _ _ fact824 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : T2Space (sp42) :=
  propLogic4 _ _ fact830 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : T25Space (sp42) :=
  propLogic105 _ _ fact829 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : TopologyByExample.FunctionallyHausdorffSpace (sp42) :=
  propLogic105 _ _ fact828 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : RegularSpace (sp42) :=
  propLogic4 _ _ fact834 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic107 _ _ fact836 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(NormalSpace (sp42)) :=
  propLogic32 _ _ fact839 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic32 _ _ fact841 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic13 _ _ fact843 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : TopologyByExample.PathPreconnectedSpace (sp42) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : PreconnectedSpace (sp42) :=
  propLogic3 _ _ fact1394 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : TopologyByExample.ArcConnectedSpace (sp42) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : LocallyConnectedSpace (sp42) :=
  propLogic4 _ _ fact850 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic32 _ _ fact854 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact1398 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  have _h2835 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact1400 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h2840 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1403 : ¬(Subsingleton (sp42)) :=
  propLogic1 _ _ fact1400 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic48 _ _ _ fact1394 fact1403 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic32 _ _ fact873 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact1405 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic9 _ _ _ fact1395 fact1406 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact1407 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(ZeroDimensionalSpace (sp42)) :=
  have _h2855 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  have _h2858 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic32 _ _ fact875 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic105 _ _ fact1245 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(CompactSpace (sp42)) :=
  propLogic32 _ _ fact878 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(ParacompactSpace (sp42)) :=
  propLogic13 _ _ fact872 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1415 : TopologyByExample.HasClosedPoint (sp40) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(T0Space (sp40)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(T0Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1416 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(T1Space (sp40)) :=
  propLogic1 _ _ fact1416 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(T1Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1418 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(T2Space (sp40)) :=
  propLogic1 _ _ fact1418 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(T2Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1420 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(T25Space (sp40)) :=
  propLogic1 _ _ fact1420 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(T25Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1422 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic0 _ _ fact1422 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1415 fact1424
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : RegularSpace (sp40) :=
  propLogic81 _ _ _ fact397 fact474 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : RegularSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact921 fact1426
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : CompletelyRegularSpace (sp40) :=
  propLogic61 _ _ _ fact397 fact479 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : CompletelyRegularSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1415 Shared02.fact922 fact1428
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : NormalSpace (sp40) :=
  propLogic81 _ _ _ fact397 fact423 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : NormalSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact469 fact1430
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic120 _ _ _ fact397 fact1257 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1415 fact1432
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic84 _ _ _ fact397 fact1259 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1434
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : PreconnectedSpace (sp40) :=
  propLogic61 _ _ _ fact397 fact431 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : PreconnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact439 fact1436
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : TopologyByExample.PathPreconnectedSpace (sp40) :=
  propLogic81 _ _ _ fact397 fact430 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact438 fact1438
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : TopologyByExample.ArcConnectedSpace (sp40) :=
  propLogic61 _ _ _ fact397 fact429 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact1220 fact1440
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : LocallyConnectedSpace (sp40) :=
  propLogic81 _ _ _ fact397 fact441 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : LocallyConnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact420 fact1442
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic84 _ _ _ fact397 fact444
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1444
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1446
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic24 _ _ fact397 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1448 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  have _h2939 : Nontrivial TopologyByExample.LongLine := condition1359
  propLogic110 _ _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact439 fact1436 fact1449
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact1450 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1452
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1454
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1454 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1456
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic1 _ _ fact1456 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1458
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic47 _ _ fact397 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1460
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic0 _ _ fact1416 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1462 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(DiscreteTopology (sp40)) :=
  propLogic0 _ _ fact1460 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(DiscreteTopology (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1415 fact1464 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic0 _ _ fact1434 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared03.fact413 fact1415 fact1466 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic8 _ _ _ fact1442 fact1444 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared03.fact413 fact1415 fact1468
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic61 _ _ _ fact397 fact1289
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.ConeLexicographicSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact449 fact1470
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(CompactSpace (sp4)) :=
  propLogic111 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(ParacompactSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared03.fact413 fact1415 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp40)))

private theorem fact1474 : TopologyByExample.HasClosedPoint (sp66) :=
  propLogic214 _ _ _ Shared02.fact384 («conditional_rule.sum-has-closed-point» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(T0Space (sp32)) :=
  propLogic47 _ _ fact1474 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(T1Space (sp32)) :=
  propLogic1 _ _ fact1475 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : LocallyPathConnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared02.fact391 Shared03.fact419
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : LocallyPathConnectedSpace (sp32) :=
  propLogic81 _ _ _ fact1474 fact1477
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic47 _ _ fact1474 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(T2Space (sp32)) :=
  propLogic10 _ _ _ fact1478 fact1479 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(T25Space (sp32)) :=
  propLogic1 _ _ fact1480 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic0 _ _ fact1481 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : RegularSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact266 Shared02.fact921 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : RegularSpace (sp32) :=
  propLogic81 _ _ _ fact1474 fact1483 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : CompletelyRegularSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact243 Shared02.fact922 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : CompletelyRegularSpace (sp32) :=
  propLogic61 _ _ _ fact1474 fact1485 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : NormalSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact260 Shared03.fact469 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : NormalSpace (sp32) :=
  propLogic81 _ _ _ fact1474 fact1487 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic120 _ _ _ fact1474 fact1489 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic84 _ _ _ fact1474 fact1491 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1493 : Nonempty TopologyByExample.ContinuumCube := by
  have h3027 : Nonempty TopologyByExample.ContinuumCube := inferInstance
  exact h3027

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(PreconnectedSpace (sp66)) :=
  have _h3028 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h3029 : Nonempty TopologyByExample.LongLine := condition1261
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(PreconnectedSpace (sp32)) :=
  propLogic120 _ _ _ fact1474 fact1494 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h3034 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h3035 : Nonempty TopologyByExample.LongLine := condition1261
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic84 _ _ _ fact1474 fact1496 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1496 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic120 _ _ _ fact1474 fact1498 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : LocallyConnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared02.fact392 Shared03.fact420 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : LocallyConnectedSpace (sp32) :=
  propLogic81 _ _ _ fact1474 fact1500 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic24 _ _ fact1474 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact1502 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic47 _ _ fact1474 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic47 _ _ fact1474 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic0 _ _ fact1505 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic1 _ _ fact1480 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic47 _ _ fact1474 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic0 _ _ fact1475 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(DiscreteTopology (sp32)) :=
  propLogic0 _ _ fact1508 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic0 _ _ fact1492 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic0 _ _ fact1511 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact248 Shared03.fact449
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic61 _ _ _ fact1474 fact1513
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(CompactSpace (sp66)) :=
  propLogic97 _ _ _ Shared03.fact414 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(CompactSpace (sp32)) :=
  propLogic120 _ _ _ fact1474 fact1515 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(ParacompactSpace (sp66)) :=
  propLogic97 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(ParacompactSpace (sp32)) :=
  propLogic84 _ _ _ fact1474 fact1517 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : T0Space (sp55) :=
  propLogic137 _ _ _ Shared01.fact1119 fact274 («conditional_rule.sum-t0» (X := (unitInterval)) (Y
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : T1Space (sp55) :=
  propLogic137 _ _ _ Shared01.fact1105 fact273 («conditional_rule.sum-t1» (X := (unitInterval)) (Y
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : T2Space (sp55) :=
  propLogic137 _ _ _ Shared01.fact1104 fact272 («conditional_rule.sum-t2» (X := (unitInterval)) (Y
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : T25Space (sp55) :=
  propLogic137 _ _ _ Shared01.fact1123 fact282 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : TopologyByExample.FunctionallyHausdorffSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact1103 fact281 («conditional_rule.sum-functionally-hausdorff» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : RegularSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact1091 fact287 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic93 _ _ _ fact290 («conditional_rule.sum-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(NormalSpace (sp55)) :=
  propLogic93 _ _ _ fact293 («conditional_rule.sum-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic93 _ _ _ fact295 («conditional_rule.sum-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic93 _ _ _ fact297 («conditional_rule.sum-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(PreconnectedSpace (sp55)) :=
  have _h3101 : Nonempty unitInterval := condition1227
  have _h3102 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  have _h3105 : Nonempty unitInterval := condition1227
  have _h3106 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact1530 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : LocallyConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact1109 fact306 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : LocallyPathConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact1110 fact305 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : TopologyByExample.LocallyArcConnectedSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact1081 fact327 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic0 _ _ fact1529 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic93 _ _ _ fact316 («conditional_rule.sum-totally-path-disconnected» (X := (unitInterval))
    (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic12 _ _ _ fact1520 fact1536 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h3123 : Nonempty unitInterval := condition1227
  have _h3124 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic93 _ _ _ fact321 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic93 _ _ _ fact323 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic93 _ _ _ fact325 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic93 _ _ _ fact328 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(DiscreteTopology (sp55)) :=
  propLogic93 _ _ _ fact315 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic93 _ _ _ fact332 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic93 _ _ _ fact334 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted :=
    TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic137 _ _ _ Shared01.fact1098 fact1546 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(CompactSpace (sp55)) :=
  propLogic93 _ _ _ fact338 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(ParacompactSpace (sp55)) :=
  propLogic93 _ _ _ fact331 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : T0Space (sp66) :=
  propLogic138 _ _ _ Shared01.fact657 Shared00.fact133 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : T1Space (sp66) :=
  propLogic138 _ _ _ Shared02.fact382 Shared03.fact411 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : T2Space (sp66) :=
  propLogic138 _ _ _ Shared02.fact381 Shared03.fact410 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : T25Space (sp66) :=
  propLogic138 _ _ _ Shared00.fact270 Shared00.fact682 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : TopologyByExample.FunctionallyHausdorffSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact254 Shared00.fact673
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : TopologyByExample.LocallyArcConnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared02.fact390 Shared03.fact418
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact1494 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic12 _ _ _ fact1551 fact1557 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h3165 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h3166 : Nonempty TopologyByExample.LongLine := condition1261
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(DiscreteTopology (sp66)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(T0Space (sp43)) :=
  have _h3183 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3184 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(T1Space (sp43)) :=
  have _h3187 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3188 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(T2Space (sp43)) :=
  have _h3191 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3192 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(T25Space (sp43)) :=
  have _h3195 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3196 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  have _h3199 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3200 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : RegularSpace (sp43) :=
  propLogic5 _ _ _ fact287 Shared03.fact704 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(CompletelyRegularSpace (sp43)) :=
  have _h3205 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3206 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact290 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(NormalSpace (sp43)) :=
  have _h3209 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact293 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(CompletelyNormalSpace (sp43)) :=
  have _h3212 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact295 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(PerfectlyNormalSpace (sp43)) :=
  have _h3215 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact297 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : PreconnectedSpace (sp43) :=
  propLogic5 _ _ _ fact320 Shared03.fact615 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : TopologyByExample.PathPreconnectedSpace (sp43) :=
  propLogic5 _ _ _ fact491 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : TopologyByExample.ArcConnectedSpace (sp43) :=
  propLogic130 _ _ _ _ Shared03.fact695 fact494 fact316
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : LocallyConnectedSpace (sp43) :=
  propLogic5 _ _ _ fact306 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : LocallyPathConnectedSpace (sp43) :=
  propLogic5 _ _ _ fact305 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : TopologyByExample.LocallyArcConnectedSpace (sp43) :=
  have _h3228 : Nontrivial TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition374
  propLogic131 _ _ _ _ fact494 fact327 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic167 _ _ _ fact377 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1583 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  have _h3235 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3236 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact378 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  have _h3239 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3240 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact316 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TotallyDisconnectedSpace (sp43)) :=
  have _h3243 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3244 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact321 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TotallySeparatedSpace (sp43)) :=
  have _h3247 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3248 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact323 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(ZeroDimensionalSpace (sp43)) :=
  have _h3251 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3252 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact325 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  have _h3255 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3256 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact328 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : ¬(DiscreteTopology (sp43)) :=
  have _h3259 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact315 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  have _h3262 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3263 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact332 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  have _h3266 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3267 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact334 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic172 _ _ _ _ _ fact1546 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(CompactSpace (sp43)) :=
  have _h3272 : Nonempty TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted := condition299
  have _h3273 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact338 («conditional_rule.product-compact» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(ParacompactSpace (sp43)) :=
  have _h3276 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact331 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted)) (Y := (WithTopology Bool ⊤)))

private theorem condition1597 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := by
  have h3279 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := inferInstance
  exact h3279

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(T0Space (sp61)) :=
  have _h3280 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3281 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(T1Space (sp61)) :=
  have _h3284 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3285 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(T2Space (sp61)) :=
  have _h3288 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3289 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(T25Space (sp61)) :=
  have _h3292 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3293 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit :=
    TopologyByExample.CorkscrewDispersionTreeUnit.stronglyConnectedSpace

private theorem fact1603 : ¬(Subsingleton TopologyByExample.CorkscrewDispersionTreeUnit) :=
    TopologyByExample.CorkscrewDispersionTreeUnit.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic12 _ _ _ fact1602 fact1603 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  have _h3298 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3299 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1604 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : RegularSpace TopologyByExample.CorkscrewDispersionTreeUnit :=
    TopologyByExample.CorkscrewDispersionTreeUnit.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : RegularSpace (sp61) :=
  propLogic5 _ _ _ fact1606 Shared03.fact704 (fun _ _ ↦ «conditional_rule.product-regular.forward»
    (X := (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : T1Space TopologyByExample.CorkscrewDispersionTreeUnit :=
    TopologyByExample.CorkscrewDispersionTreeUnit.t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : T0Space TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic3 _ _ fact1608 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(CompletelyRegularSpace TopologyByExample.CorkscrewDispersionTreeUnit)
    :=
  propLogic38 _ _ _ fact1609 fact1604 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(CompletelyRegularSpace (sp61)) :=
  have _h3308 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3309 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1610 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

private theorem fact1612 : R0Space TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic3 _ _ fact1608 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(NormalSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic39 _ _ _ fact1612 fact1610 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(NormalSpace (sp61)) :=
  have _h3316 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact1613 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(CompletelyNormalSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic0 _ _ fact1613 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(CompletelyNormalSpace (sp61)) :=
  have _h3321 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact1615 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(PerfectlyNormalSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic1 _ _ fact1615 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : ¬(PerfectlyNormalSpace (sp61)) :=
  have _h3326 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact1617 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : PreconnectedSpace TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic3 _ _ fact1602 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : PreconnectedSpace (sp61) :=
  propLogic5 _ _ _ fact1619 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : TopologyByExample.HasDispersionPoint
    TopologyByExample.CorkscrewDispersionTreeUnit :=
    TopologyByExample.CorkscrewDispersionTreeUnit.hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic36 _ _ _ fact1608 fact1621 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic2 _ _ _ fact1622 fact1603 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  have _h3337 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3338 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1623 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact1624 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(LocallyConnectedSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic11 _ _ _ fact1621 fact1623 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(LocallyConnectedSpace (sp61)) :=
  have _h3345 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3346 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1626 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(LocallyPathConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic11 _ _ _ fact1619 fact1623 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : ¬(LocallyPathConnectedSpace (sp61)) :=
  have _h3351 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3352 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1628 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic0 _ _ fact1629 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic167 _ _ _ fact1603 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact1631 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : TopologyByExample.StronglyConnectedSpace (sp61) :=
  propLogic5 _ _ _ fact1602 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  have _h3363 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3364 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(TotallyDisconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic9 _ _ _ fact1619 fact1603 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TotallyDisconnectedSpace (sp61)) :=
  have _h3369 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3370 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1635 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(TotallySeparatedSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic1 _ _ fact1604 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : ¬(TotallySeparatedSpace (sp61)) :=
  have _h3375 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3376 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1637 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(ZeroDimensionalSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic1 _ _ fact1610 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(ZeroDimensionalSpace (sp61)) :=
  have _h3381 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3382 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1639 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic8 _ _ _ fact1608 fact1635 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  have _h3387 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3388 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1641 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(DiscreteTopology TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic66 _ _ _ fact1619 fact1603 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(DiscreteTopology (sp61)) :=
  have _h3393 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact1643 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

private theorem fact1645 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic1 _ _ fact1604 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic0 _ _ fact1645 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  have _h3400 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3401 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1646 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic0 _ _ fact1646 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  have _h3406 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3407 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1648 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CorkscrewDispersionTreeUnit :=
    TopologyByExample.CorkscrewDispersionTreeUnit.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic172 _ _ _ _ _ fact1650 Shared03.fact689
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

private theorem fact1652 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic27 _ _ _ fact1606 fact1610 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(CompactSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic0 _ _ fact1652 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(CompactSpace (sp61)) :=
  have _h3416 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  have _h3417 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic100 _ _ _ fact1653 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : T25Space TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic36 _ _ _ fact1609 fact1606 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : T2Space TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic3 _ _ fact1655 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(ParacompactSpace TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic39 _ _ _ fact1656 fact1613 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(ParacompactSpace (sp61)) :=
  have _h3426 : Nonempty (WithTopology Bool ⊤) := condition722
  propLogic28 _ _ fact1657 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : T0Space (sp70) :=
  propLogic138 _ _ _ Shared01.fact860 fact825 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : T1Space (sp70) :=
  propLogic138 _ _ _ Shared01.fact828 fact824 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : T2Space (sp70) :=
  propLogic138 _ _ _ Shared01.fact827 fact830 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : T25Space (sp70) :=
  propLogic138 _ _ _ Shared01.fact875 fact829 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : TopologyByExample.FunctionallyHausdorffSpace (sp70) :=
  propLogic138 _ _ _ Shared01.fact848 fact828 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Bool)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : RegularSpace (sp70) :=
  propLogic138 _ _ _ Shared01.fact852 fact834 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(CompletelyRegularSpace (sp70)) :=
  propLogic97 _ _ _ fact836 («conditional_rule.sum-completely-regular» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(NormalSpace (sp70)) :=
  propLogic97 _ _ _ fact839 («conditional_rule.sum-normal» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic97 _ _ _ fact841 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic97 _ _ _ fact843 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem condition1669 : Nonempty Bool := by
  have h3450 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h3450
  have h3449 : Nonempty Bool := (by
    let X := Bool
    let h_nontrivial := h3450
    exact (inferInstance))
  exact h3449

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(PreconnectedSpace (sp70)) :=
  have _h3451 : Nonempty Bool := condition1669
  have _h3452 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(TopologyByExample.PathPreconnectedSpace (sp70)) :=
  have _h3455 : Nonempty Bool := condition1669
  have _h3456 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(TopologyByExample.ArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact1671 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : LocallyConnectedSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact281 fact850 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic97 _ _ _ fact854 («conditional_rule.sum-locally-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic97 _ _ _ fact856 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  propLogic0 _ _ fact1670 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic8 _ _ _ fact1673 fact1671 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h3471 : Nonempty Bool := condition1669
  have _h3472 : Nonempty TopologyByExample.DeletedCorkscrewBernsteinSpace := condition845
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : TopologyByExample.TotallyPathDisconnectedSpace (sp70) :=
  propLogic138 _ _ _ Shared01.fact870 fact823 («conditional_rule.sum-totally-path-disconnected» (X
    := (Bool)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic97 _ _ _ fact863 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic97 _ _ _ fact865 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(ZeroDimensionalSpace (sp70)) :=
  propLogic97 _ _ _ fact867 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  propLogic97 _ _ _ fact869 («conditional_rule.sum-scattered» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(DiscreteTopology (sp70)) :=
  propLogic97 _ _ _ fact853 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic97 _ _ _ fact873 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic97 _ _ _ fact875 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic138 _ _ _ Shared00.fact277 fact1245 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(CompactSpace (sp70)) :=
  propLogic97 _ _ _ fact878 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(ParacompactSpace (sp70)) :=
  propLogic97 _ _ _ fact872 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1690 : TopologyByExample.SemiregularSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace :=
  propLogic4 _ _ fact834 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1691 : ¬(ExtremallyDisconnected
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic8 _ _ _ fact1690 fact867 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-semiregular-implies-zero-dimensional» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1692 : ¬(PreirreducibleSpace TopologyByExample.DeletedCorkscrewBernsteinSpace)
    :=
  propLogic1 _ _ fact1691 (fun _ ↦
    «conditional_rule.hyperconnected-implies-extremally-disconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.DeletedCorkscrewBernsteinSpace) :=
  propLogic53 _ _ _ _ fact824 fact850 fact1692 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.DeletedCorkscrewBernsteinSpace)))

private theorem fact1694 : TopologyByExample.HasClosedPoint
    TopologyByExample.CorkscrewDispersionTreeUnit :=
  have _h3506 : Nonempty TopologyByExample.CorkscrewDispersionTreeUnit := condition1597
  propLogic3 _ _ fact1608 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : T0Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact570 fact1609
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : T1Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact551 fact1608
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : T2Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact548 fact1656
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : T25Space (sp19) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact573 fact1655
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1604
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : RegularSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact566 fact1606
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1610
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(NormalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1613 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1615
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1617
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : PreconnectedSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact554 fact1619
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1623
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : TopologyByExample.BiconnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit :=
  propLogic3 _ _ fact1621 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic12 _ _ _ fact1707 fact1603 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1708 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(LocallyConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1626
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1628
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CorkscrewDispersionTreeUnit) :=
  propLogic9 _ _ _ fact1707 fact1643 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1712
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : TopologyByExample.HasDispersionPoint (sp19) :=
  propLogic211 _ _ _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact551 fact1608 Shared00.fact535
    fact1621 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : TopologyByExample.BiconnectedSpace (sp19) :=
  propLogic3 _ _ fact1714 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic149 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : TopologyByExample.TotallyPathDisconnectedSpace (sp19) :=
  propLogic113 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact550 fact1622
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1635
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1637
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1639
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1641 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(DiscreteTopology (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1643 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1646 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1648
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic109 _ _ _ _ _ Shared00.fact561 fact1694 Shared00.fact556 fact1650
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(CompactSpace (sp19)) :=
  propLogic173 _ _ _ _ _ Shared00.fact561 fact1694 fact1653 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(ParacompactSpace (sp19)) :=
  propLogic112 _ _ _ _ _ Shared00.fact561 fact1694 fact1657 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : T0Space (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact330 fact1609
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : T1Space (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact329 fact1608
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : T2Space (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact356 fact1656
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : T25Space (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact355 fact1655
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1604
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : RegularSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact328 fact1606
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1610
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(NormalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1613 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1615
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1617
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : PreconnectedSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact337 fact1619
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1623
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y
    := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1708 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1626
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1628
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1712
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

private theorem condition1744 : Nontrivial TopologyByExample.CorkscrewDispersionTreeUnit := by
  have h3606 : Nontrivial TopologyByExample.CorkscrewDispersionTreeUnit := inferInstance
  exact h3606

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h3607 : Nontrivial TopologyByExample.CorkscrewDispersionTreeUnit := condition1744
  propLogic110 _ _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact337 fact1619 Shared02.fact347
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact1745 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : TopologyByExample.StronglyConnectedSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact331 fact1602
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : TopologyByExample.TotallyPathDisconnectedSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact324 fact1622
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1635
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1637
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1639
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittBernsteinTPD.Space))
    (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1641 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(DiscreteTopology (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1643 («conditional_rule.wedge-discrete» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1646 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1648
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared02.fact346 fact1694 Shared02.fact343 fact1650
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(CompactSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared02.fact346 fact1694 fact1653 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(ParacompactSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared02.fact346 fact1694 fact1657 («conditional_rule.wedge-paracompact»
    (X := (TopologyByExample.HewittBernsteinTPD.Space)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : T0Space (sp36) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact806 fact1609
    («conditional_rule.wedge-t0» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : T1Space (sp36) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact767 fact1608
    («conditional_rule.wedge-t1» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(T2Space (sp36)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact807 («conditional_rule.wedge-t2» (X
    := (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(T25Space (sp36)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact772
    («conditional_rule.wedge-urysohn» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1604
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(RegularSpace (sp36)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact801
    («conditional_rule.wedge-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1610
    («conditional_rule.wedge-completely-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(NormalSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1613 («conditional_rule.wedge-normal» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1615
    («conditional_rule.wedge-completely-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1617
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : PreconnectedSpace (sp36) :=
  propLogic121 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact766 fact1619
    («conditional_rule.wedge-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1623
    («conditional_rule.wedge-path-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1708 («conditional_rule.wedge-arc-connected»
    (X := (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(LocallyConnectedSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1626
    («conditional_rule.wedge-locally-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1628
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1712
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : TopologyByExample.HasDispersionPoint (sp36) :=
  propLogic198 _ _ _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact767 fact1608 Shared03.fact787
    fact1621 («conditional_rule.wedge-dispersion-t1-t1» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : TopologyByExample.BiconnectedSpace (sp36) :=
  propLogic3 _ _ fact1775 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : TopologyByExample.StronglyConnectedSpace (sp36) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact765 fact1602
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : TopologyByExample.TotallyPathDisconnectedSpace (sp36) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact809 fact1622
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1635
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1637
    («conditional_rule.wedge-totally-separated» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1639
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1641 («conditional_rule.wedge-scattered» (X
    := (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(DiscreteTopology (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1643 («conditional_rule.wedge-discrete» (X
    := (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1646 («conditional_rule.wedge-metrizable» (X
    := (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1648
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic121 _ _ _ _ _ Shared03.fact776 fact1694 Shared03.fact769 fact1650
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(CompactSpace (sp36)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1694 fact1653 («conditional_rule.wedge-compact» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(ParacompactSpace (sp36)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1694 fact1657 («conditional_rule.wedge-paracompact»
    (X := (OnePoint ℚ)) (Y := (TopologyByExample.CorkscrewDispersionTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM :=
  propLogic36 _ _ _ fact658 fact675 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.S1ClusterCT2NonUrysohnCM)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.S1ClusterCT2NonUrysohnCM :=
    TopologyByExample.S1ClusterCT2NonUrysohnCM.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : T0Space (sp63) :=
  propLogic138 _ _ _ Shared02.fact239 Shared02.fact637 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : T1Space (sp63) :=
  propLogic138 _ _ _ Shared02.fact219 Shared02.fact645 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : T2Space (sp63) :=
  propLogic138 _ _ _ Shared02.fact217 Shared02.fact630 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : T25Space (sp63) :=
  propLogic138 _ _ _ Shared02.fact241 Shared02.fact649 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : TopologyByExample.FunctionallyHausdorffSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact228 Shared02.fact638
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : RegularSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact234 Shared02.fact644 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : CompletelyRegularSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact221 Shared02.fact625 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(NormalSpace (sp63)) :=
  propLogic97 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic97 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic97 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

private theorem condition1801 : Nonempty TopologyByExample.MADPsiSpace := by
  have h3719 : Nonempty TopologyByExample.MADPsiSpace := inferInstance
  exact h3719

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(PreconnectedSpace (sp63)) :=
  have _h3718 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3720 : Nonempty TopologyByExample.MADPsiSpace := condition1801
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  have _h3723 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3724 : Nonempty TopologyByExample.MADPsiSpace := condition1801
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact1803 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic0 _ _ fact1802 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact1808 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  have _h3739 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3740 : Nonempty TopologyByExample.MADPsiSpace := condition1801
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : TopologyByExample.TotallyPathDisconnectedSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact240 Shared02.fact647
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : TotallyDisconnectedSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact222 Shared02.fact646 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : TotallySeparatedSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact216 Shared02.fact648 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(DiscreteTopology (sp63)) :=
  propLogic100 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic97 _ _ _ Shared02.fact619 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic97 _ _ _ Shared02.fact620 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic138 _ _ _ Shared02.fact227 Shared02.fact621
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(CompactSpace (sp63)) :=
  propLogic100 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(ParacompactSpace (sp63)) :=
  propLogic97 _ _ _ Shared02.fact642 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : T0Space (sp44) :=
  propLogic137 _ _ _ Shared02.fact239 Shared01.fact862 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : T1Space (sp44) :=
  propLogic137 _ _ _ Shared02.fact219 Shared01.fact863 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : T2Space (sp44) :=
  propLogic137 _ _ _ Shared02.fact217 Shared01.fact865 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : T25Space (sp44) :=
  propLogic137 _ _ _ Shared02.fact241 Shared01.fact877 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : TopologyByExample.FunctionallyHausdorffSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact228 Shared01.fact850
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : RegularSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact234 Shared01.fact858 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : CompletelyRegularSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact221 Shared01.fact840 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : NormalSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact218 Shared01.fact855 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic93 _ _ _ Shared01.fact836 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic93 _ _ _ Shared01.fact857 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

private theorem condition1832 : Nonempty (ℕ → Bool) := by
  have h3787 : Nonempty (ℕ → Bool) := inferInstance
  exact h3787

private theorem condition1833 : Nonempty TopologyByExample.OmegaOne := by
  have h3789 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h3789

private theorem condition1834 : Nonempty ((ℕ → Bool) × (TopologyByExample.OmegaOne)) := by
  have h3788 : Nonempty (ℕ → Bool) := condition1832
  let : Nonempty (ℕ → Bool) := h3788
  have h3790 : Nonempty TopologyByExample.OmegaOne := condition1833
  let : Nonempty TopologyByExample.OmegaOne := h3790
  have h3786 : Nonempty ((ℕ → Bool) × (TopologyByExample.OmegaOne)) := inferInstance
  exact h3786

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(PreconnectedSpace (sp44)) :=
  have _h3785 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3791 : Nonempty ((ℕ → Bool) × (TopologyByExample.OmegaOne)) := condition1834
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  have _h3794 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3795 : Nonempty ((ℕ → Bool) × (TopologyByExample.OmegaOne)) := condition1834
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact1836 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic68 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic68 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic68 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic0 _ _ fact1835 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1841 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h3810 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3811 : Nonempty ((ℕ → Bool) × (TopologyByExample.OmegaOne)) := condition1834
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : TopologyByExample.TotallyPathDisconnectedSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact240 Shared01.fact872
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : TotallyDisconnectedSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact222 Shared01.fact869 («conditional_rule.sum-totally-disconnected»
    (X := (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : TotallySeparatedSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact216 Shared01.fact874 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic68 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic68 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(DiscreteTopology (sp44)) :=
  propLogic68 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic93 _ _ _ Shared01.fact851 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic93 _ _ _ Shared01.fact824 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic137 _ _ _ Shared02.fact227 Shared01.fact844
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.CompleteErdos)) (Y :=
    ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(CompactSpace (sp44)) :=
  propLogic68 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(ParacompactSpace (sp44)) :=
  propLogic93 _ _ _ Shared01.fact856 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := ((ℕ → Bool) × (TopologyByExample.OmegaOne))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : T0Space (sp65) :=
  propLogic138 _ _ _ Shared02.fact239 Shared03.fact1152 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : T1Space (sp65) :=
  propLogic138 _ _ _ Shared02.fact219 Shared03.fact1165 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : T2Space (sp65) :=
  propLogic138 _ _ _ Shared02.fact217 Shared03.fact1141 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : T25Space (sp65) :=
  propLogic138 _ _ _ Shared02.fact241 Shared03.fact1173 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : TopologyByExample.FunctionallyHausdorffSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact228 Shared03.fact1153
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : RegularSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact234 Shared03.fact1143 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : CompletelyRegularSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact221 Shared03.fact1144 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : NormalSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact218 Shared03.fact1157 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : CompletelyNormalSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact214 Shared03.fact1156 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(PreconnectedSpace (sp65)) :=
  have _h3856 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3857 : Nonempty TopologyByExample.OmegaOne := condition1833
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h3860 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3861 : Nonempty TopologyByExample.OmegaOne := condition1833
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.CompleteErdos))
    (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1866 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact230 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact231 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact232 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1865 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1871 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h3876 : Nonempty TopologyByExample.CompleteErdos := condition1097
  have _h3877 : Nonempty TopologyByExample.OmegaOne := condition1833
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : TopologyByExample.TotallyPathDisconnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact240 Shared03.fact1170
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y
    := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : TotallyDisconnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact222 Shared03.fact1168
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : TotallySeparatedSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact216 Shared01.fact570 («conditional_rule.sum-totally-separated» (X
    := (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact223 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact235 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(DiscreteTopology (sp65)) :=
  propLogic100 _ _ _ Shared02.fact224 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic138 _ _ _ Shared02.fact227 Shared03.fact1149
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.CompleteErdos)) (Y :=
    (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(CompactSpace (sp65)) :=
  propLogic100 _ _ _ Shared02.fact210 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(ParacompactSpace (sp65)) :=
  propLogic97 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CompleteErdos)) (Y := (TopologyByExample.OmegaOne)))

private theorem fact1885 : TopologyByExample.HasClosedPoint (sp45) :=
  propLogic214 _ _ _ Shared02.fact121 («conditional_rule.sum-has-closed-point» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(T0Space (sp20)) :=
  propLogic47 _ _ fact1885 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(T1Space (sp20)) :=
  propLogic1 _ _ fact1886 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(T2Space (sp20)) :=
  propLogic1 _ _ fact1887 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(T25Space (sp20)) :=
  propLogic1 _ _ fact1888 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic0 _ _ fact1889 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : RegularSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact129 Shared00.fact266 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : RegularSpace (sp20) :=
  propLogic81 _ _ _ fact1885 fact1891 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : CompletelyRegularSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact112 Shared00.fact243 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : CompletelyRegularSpace (sp20) :=
  propLogic61 _ _ _ fact1885 fact1893 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : NormalSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact109 Shared00.fact260 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : NormalSpace (sp20) :=
  propLogic81 _ _ _ fact1885 fact1895 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic97 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic120 _ _ _ fact1885 fact1897 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic84 _ _ _ fact1885 fact1899 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp45)))

private theorem condition1901 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h3935 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h3935

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(PreconnectedSpace (sp45)) :=
  have _h3936 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1901
  have _h3937 : Nonempty TopologyByExample.ContinuumCube := condition1493
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(PreconnectedSpace (sp20)) :=
  propLogic120 _ _ _ fact1885 fact1902 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h3942 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1901
  have _h3943 : Nonempty TopologyByExample.ContinuumCube := condition1493
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic84 _ _ _ fact1885 fact1904 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact1904 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic120 _ _ _ fact1885 fact1906 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : LocallyConnectedSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact123 Shared02.fact392 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : LocallyConnectedSpace (sp20) :=
  propLogic81 _ _ _ fact1885 fact1908 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic84 _ _ _ fact1885 fact1910
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic47 _ _ fact1885 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic24 _ _ fact1885 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact1913 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic47 _ _ fact1885 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic47 _ _ fact1885 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic0 _ _ fact1916 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic1 _ _ fact1917 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic47 _ _ fact1885 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic0 _ _ fact1886 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp20)))

private theorem fact1921 : ¬(WeaklyLocallyCompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact134 («conditional_rule.sum-weakly-locally-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact1922 : ¬(WeaklyLocallyCompactSpace (sp20)) :=
  propLogic84 _ _ _ fact1885 fact1921
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(DiscreteTopology (sp20)) :=
  propLogic0 _ _ fact1922 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic0 _ _ fact1900 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic8 _ _ _ fact1909 fact1911 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : TopologyByExample.CountablyMetacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact115 Shared00.fact248
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic61 _ _ _ fact1885 fact1926
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(CompactSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(CompactSpace (sp20)) :=
  propLogic120 _ _ _ fact1885 fact1928 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ParacompactSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact107 Shared00.fact264 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ParacompactSpace (sp20) :=
  propLogic81 _ _ _ fact1885 fact1930 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : T0Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact122 Shared01.fact657 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : T1Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact110 Shared02.fact382 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : T2Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact108 Shared02.fact381 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : T25Space (sp45) :=
  propLogic138 _ _ _ Shared02.fact133 Shared00.fact270 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : TopologyByExample.FunctionallyHausdorffSpace (sp45) :=
  propLogic138 _ _ _ Shared02.fact120 Shared00.fact254
    («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic0 _ _ fact1902 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic12 _ _ _ fact1933 fact1939 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h4017 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition1901
  have _h4018 : Nonempty TopologyByExample.ContinuumCube := condition1493
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(ZeroDimensionalSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(DiscreteTopology (sp45)) :=
  propLogic100 _ _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic97 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic100 _ _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (TopologyByExample.ContinuumCube)))

private theorem fact1949 : TopologyByExample.HasClosedPoint ℕ :=
  have _h4036 : Nonempty ℕ := condition1152
  propLogic3 _ _ Shared02.fact274 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(T0Space (sp74)) :=
  propLogic47 _ _ fact1949 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : ¬(T1Space (sp74)) :=
  propLogic1 _ _ fact1950 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : LocallyPathConnectedSpace (sp74) :=
  propLogic45 _ _ _ fact1949 Shared02.fact266
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  propLogic47 _ _ fact1949 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(T2Space (sp74)) :=
  propLogic10 _ _ _ fact1952 fact1953 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(T25Space (sp74)) :=
  propLogic1 _ _ fact1954 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  propLogic0 _ _ fact1955 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : RegularSpace (sp74) :=
  propLogic45 _ _ _ fact1949 Shared03.fact703 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : CompletelyRegularSpace (sp74) :=
  propLogic43 _ _ _ fact1949 Shared03.fact679
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : NormalSpace (sp74) :=
  propLogic45 _ _ _ fact1949 Shared02.fact268 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : CompletelyNormalSpace (sp74) :=
  propLogic43 _ _ _ fact1949 Shared02.fact250
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : PerfectlyNormalSpace ℕ :=
  propLogic4 _ _ Shared03.fact698 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal»
    (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : PerfectlyNormalSpace (sp74) :=
  propLogic45 _ _ _ fact1949 fact1961 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(PreconnectedSpace (sp74)) :=
  propLogic44 _ _ _ fact1949 Shared03.fact684 («conditional_rule.indiscrete-loop-blowup-connected»
    (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  propLogic46 _ _ _ fact1949 Shared03.fact701
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic44 _ _ _ fact1949 Shared02.fact246
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : LocallyConnectedSpace (sp74) :=
  propLogic45 _ _ _ fact1949 Shared02.fact265
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic24 _ _ fact1949 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact1967 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  propLogic47 _ _ fact1949 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  propLogic47 _ _ fact1949 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TotallyDisconnectedSpace (sp74)) :=
  propLogic0 _ _ fact1970 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(TotallySeparatedSpace (sp74)) :=
  propLogic1 _ _ fact1954 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(ZeroDimensionalSpace (sp74)) :=
  propLogic47 _ _ fact1949 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic0 _ _ fact1950 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(DiscreteTopology (sp74)) :=
  propLogic0 _ _ fact1973 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic0 _ _ fact1954 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic0 _ _ fact1976 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic43 _ _ _ fact1949 Shared03.fact688
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(CompactSpace (sp74)) :=
  propLogic44 _ _ _ fact1949 Shared03.fact671 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ParacompactSpace (sp74) :=
  propLogic45 _ _ _ fact1949 Shared03.fact699
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (ℕ)))

private theorem fact1981 : TopologyByExample.HasClosedPoint (sp58) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(T0Space (sp58)) :=
  propLogic47 _ _ Shared02.fact384 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(T0Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact1982 («conditional_rule.wedge-t0» (X := (ℝ))
    (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(T1Space (sp58)) :=
  propLogic1 _ _ fact1982 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(T1Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact1984 («conditional_rule.wedge-t1» (X := (ℝ))
    (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : TopologyByExample.PathPreconnectedSpace (sp58) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact244
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic24 _ _ Shared02.fact384 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(T2Space (sp58)) :=
  propLogic10 _ _ _ fact1986 fact1987 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(T2Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact1988 («conditional_rule.wedge-t2» (X := (ℝ))
    (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(T25Space (sp58)) :=
  propLogic1 _ _ fact1988 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(T25Space (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact1990 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic0 _ _ fact1990 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1981 fact1992
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : RegularSpace (sp58) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact266
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : RegularSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1981 Shared03.fact820 fact1994
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : CompletelyRegularSpace (sp58) :=
  propLogic61 _ _ _ Shared02.fact384 Shared00.fact243
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : CompletelyRegularSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1981 Shared03.fact819 fact1996
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : NormalSpace (sp58) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact260
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : NormalSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact216 fact1998
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(CompletelyNormalSpace (sp58)) :=
  propLogic120 _ _ _ Shared02.fact384 Shared02.fact387
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1981 fact2000
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic84 _ _ _ Shared02.fact384 Shared00.fact238
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2002
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : PreconnectedSpace (sp58) :=
  propLogic61 _ _ _ Shared02.fact384 Shared00.fact245
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : PreconnectedSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact182 fact2004
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact181 fact1986
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1981 fact1987 («conditional_rule.wedge-arc-connected»
    (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : LocallyConnectedSpace (sp58) :=
  propLogic81 _ _ _ Shared02.fact384 Shared02.fact392
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : LocallyConnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact207 fact2008
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : LocallyPathConnectedSpace (sp58) :=
  propLogic81 _ _ _ Shared02.fact384 Shared02.fact391
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : LocallyPathConnectedSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact206 fact2010
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic47 _ _ Shared02.fact384
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2012
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic196 _ _ _ fact1983 fact2001 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp27)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  propLogic47 _ _ Shared02.fact384
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2015
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic8 _ _ _ fact2009 fact2016 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic47 _ _ Shared02.fact384
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2018
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic0 _ _ fact2018 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2020
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic1 _ _ fact1988 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2022
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic47 _ _ Shared02.fact384 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2024
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic0 _ _ fact1982 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2026 («conditional_rule.wedge-scattered» (X
    := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(DiscreteTopology (sp58)) :=
  propLogic0 _ _ fact2024 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(DiscreteTopology (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1981 fact2028 («conditional_rule.wedge-discrete» (X :=
    (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic0 _ _ fact2002 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact1981 fact2030 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic0 _ _ fact2030 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact1981 fact2032
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic61 _ _ _ Shared02.fact384 Shared00.fact248
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact188 fact2034
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(CompactSpace (sp27)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ParacompactSpace (sp58) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact264
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ParacompactSpace (sp27) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact1981 Shared01.fact221 fact2037
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp58)))

private theorem fact2039 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(T0Space (sp28)) :=
  propLogic47 _ _ fact2039 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(T1Space (sp28)) :=
  propLogic1 _ _ fact2040 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp28)))

private theorem fact2042 : LocallyPathConnectedSpace ((ℕ) × (TopologyByExample.PosetTwoZeros)) :=
  propLogic49 _ _ _ Shared02.fact266 Shared03.fact1036 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2043 : LocallyPathConnectedSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic18 _ _ fact2042 («conditional_rule.uniform-cone-locally-path-connected» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : LocallyPathConnectedSpace (sp28) :=
  propLogic45 _ _ _ fact2039 fact2043
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic47 _ _ fact2039 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : ¬(T2Space (sp28)) :=
  propLogic10 _ _ _ fact2044 fact2045 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(T25Space (sp28)) :=
  propLogic1 _ _ fact2046 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic0 _ _ fact2047 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2049 : Nonempty TopologyByExample.PosetTwoZeros := by
  have h4239 : Nonempty TopologyByExample.PosetTwoZeros := inferInstance
  exact h4239

private theorem fact2050 : ¬(RegularSpace ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  have _h4238 : Nonempty ℕ := condition1152
  have _h4240 : Nonempty TopologyByExample.PosetTwoZeros := condition2049
  propLogic93 _ _ _ Shared03.fact1018 («conditional_rule.product-regular» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2051 : ¬(RegularSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))) :=
  propLogic32 _ _ fact2050 («conditional_rule.uniform-cone-regular-reflection» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(RegularSpace (sp28)) :=
  propLogic46 _ _ _ fact2039 fact2051 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2053 : ¬(CompletelyRegularSpace ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  have _h4247 : Nonempty ℕ := condition1152
  have _h4248 : Nonempty TopologyByExample.PosetTwoZeros := condition2049
  propLogic93 _ _ _ Shared03.fact1019 («conditional_rule.product-completely-regular» (X := (ℕ)) (Y
    := (TopologyByExample.PosetTwoZeros)))

private theorem fact2054 : ¬(CompletelyRegularSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))) :=
  propLogic107 _ _ fact2053 («conditional_rule.uniform-cone-completely-regular» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic44 _ _ _ fact2039 fact2054 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2056 : NormalSpace ((ℕ) × (TopologyByExample.PosetTwoZeros)) :=
  have _h4255 : Nonempty ℕ := condition1152
  propLogic45 _ _ _ Shared03.fact669 Shared03.fact1037
    («conditional_rule.product-with-discrete-first-factor-normal» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2057 : TopologyByExample.CountablyParacompactSpace ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)) :=
  have _h4258 : Nonempty ℕ := condition1152
  propLogic43 _ _ _ Shared03.fact669 Shared03.fact1024
    («conditional_rule.product-with-discrete-first-factor-countably-paracompact» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2058 : NormalSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic80 _ _ _ fact2056 fact2057 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := ((ℕ) × (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : NormalSpace (sp28) :=
  propLogic45 _ _ _ fact2039 fact2058 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2060 : ¬(CompletelyNormalSpace ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  have _h4265 : Nonempty ℕ := condition1152
  propLogic28 _ _ Shared03.fact1012 («conditional_rule.product-completely-normal-second-factor» (X
    := (ℕ)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact2061 : ¬(CompletelyNormalSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))) :=
  propLogic32 _ _ fact2060 («conditional_rule.uniform-cone-completely-normal-reflection» (X := ((ℕ)
    × (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic44 _ _ _ fact2039 fact2061 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2063 : ¬(PerfectlyNormalSpace ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  have _h4272 : Nonempty ℕ := condition1152
  propLogic28 _ _ Shared03.fact1013 («conditional_rule.product-perfectly-normal-second-factor» (X
    := (ℕ)) (Y := (TopologyByExample.PosetTwoZeros)))

private theorem fact2064 : ¬(PerfectlyNormalSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))) :=
  propLogic13 _ _ fact2063 («conditional_rule.uniform-cone-perfectly-normal» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic46 _ _ _ fact2039 fact2064 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2066 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

private theorem fact2067 : PreconnectedSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic3 _ _ fact2066 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : PreconnectedSpace (sp28) :=
  propLogic43 _ _ _ fact2039 fact2067 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic45 _ _ _ fact2039 fact2066 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2070 : TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone ((ℕ)
    × (TopologyByExample.PosetTwoZeros))) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : TopologyByExample.ArcConnectedSpace (sp28) :=
  propLogic43 _ _ _ fact2039 fact2070 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2072 : LocallyConnectedSpace ((ℕ) × (TopologyByExample.PosetTwoZeros)) :=
  propLogic49 _ _ _ Shared02.fact265 Shared03.fact1035 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2073 : LocallyConnectedSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic4 _ _ fact2072 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : LocallyConnectedSpace (sp28) :=
  propLogic45 _ _ _ fact2039 fact2073 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic24 _ _ fact2039 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic1 _ _ fact2075 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic47 _ _ fact2039 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic47 _ _ fact2039 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic0 _ _ fact2078 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic1 _ _ fact2046 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic47 _ _ fact2039 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic0 _ _ fact2040 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp28)))

private theorem fact2083 : ¬(CompactSpace ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  have _h4314 : Nonempty ℕ := condition1152
  have _h4315 : Nonempty TopologyByExample.PosetTwoZeros := condition2049
  propLogic68 _ _ _ Shared03.fact671 («conditional_rule.product-compact» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2084 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))) :=
  propLogic107 _ _ fact2083 («conditional_rule.uniform-cone-weakly-locally-compact» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

private theorem fact2085 : ¬(WeaklyLocallyCompactSpace (sp28)) :=
  propLogic46 _ _ _ fact2039 fact2084
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(DiscreteTopology (sp28)) :=
  propLogic0 _ _ fact2085 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic0 _ _ fact2052 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp28)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic0 _ _ fact2087 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp28)))

private theorem fact2089 : TopologyByExample.CountablyMetacompactSpace ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)) :=
  propLogic215 _ _ _ _ _ Shared03.fact688 Shared03.fact1011
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2090 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros))) :=
  propLogic105 _ _ fact2089 («conditional_rule.uniform-cone-countably-metacompact» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic43 _ _ _ fact2039 fact2090
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2092 : ¬(CompactSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros)))) :=
  propLogic32 _ _ fact2083 («conditional_rule.uniform-cone-compact-reflection» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(CompactSpace (sp28)) :=
  propLogic44 _ _ _ fact2039 fact2092 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2094 : ParacompactSpace ((ℕ) × (TopologyByExample.PosetTwoZeros)) :=
  propLogic126 _ _ _ Shared03.fact699 Shared03.fact1011
    («conditional_rule.product-paracompact-compact» (X := (ℕ)) (Y :=
    (TopologyByExample.PosetTwoZeros)))

private theorem fact2095 : ParacompactSpace (TopologyByExample.UniformCone ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))) :=
  propLogic14 _ _ fact2094 («conditional_rule.uniform-cone-paracompact» (X := ((ℕ) ×
    (TopologyByExample.PosetTwoZeros))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ParacompactSpace (sp28) :=
  propLogic45 _ _ _ fact2039 fact2095 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.UniformCone ((ℕ) × (TopologyByExample.PosetTwoZeros)))))

private theorem fact2097 : TopologyByExample.HasClosedPoint (sp57) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(T0Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 Shared02.fact395 («conditional_rule.wedge-t0» (X
    := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(T1Space (sp57)) :=
  propLogic1 _ _ Shared02.fact395 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(T1Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2099 («conditional_rule.wedge-t1» (X := (ℝ))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(T2Space (sp57)) :=
  propLogic10 _ _ _ Shared02.fact394 Shared02.fact389 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(T2Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2101 («conditional_rule.wedge-t2» (X := (ℝ))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(T25Space (sp57)) :=
  propLogic1 _ _ fact2101 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(T25Space (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2103 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  propLogic0 _ _ fact2103 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact2097 fact2105
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : RegularSpace (sp57) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact266
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : RegularSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact2097 Shared03.fact820 fact2107
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : CompletelyRegularSpace (sp57) :=
  propLogic61 _ _ _ Shared02.fact384 Shared00.fact243
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : CompletelyRegularSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact2097 Shared03.fact819 fact2109
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : NormalSpace (sp57) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact260
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : NormalSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact216 fact2111
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact2097 Shared02.fact388
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(PerfectlyNormalSpace (sp57)) :=
  propLogic84 _ _ _ Shared02.fact384 Shared00.fact238
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2114
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : PreconnectedSpace (sp57) :=
  propLogic61 _ _ _ Shared02.fact384 Shared00.fact245
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : PreconnectedSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact182 fact2116
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : TopologyByExample.PathPreconnectedSpace (sp57) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact244
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact181 fact2118
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : TopologyByExample.ArcConnectedSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact78 Shared02.fact386
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : LocallyConnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact207 Shared02.fact393
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : LocallyPathConnectedSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact206 Shared02.fact394
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 Shared02.fact389
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic196 _ _ _ fact2098 fact2113 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp26)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  propLogic47 _ _ Shared02.fact384
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2125
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic8 _ _ _ fact2121 fact2126 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 Shared02.fact397
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TotallyDisconnectedSpace (sp57)) :=
  propLogic0 _ _ Shared02.fact397 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2129
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TotallySeparatedSpace (sp57)) :=
  propLogic1 _ _ fact2101 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2131
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic47 _ _ Shared02.fact384 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2133
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 Shared02.fact396
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(DiscreteTopology (sp57)) :=
  propLogic0 _ _ fact2133 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : ¬(DiscreteTopology (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact2097 fact2136 («conditional_rule.wedge-discrete» (X :=
    (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  propLogic0 _ _ fact2114 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact2097 fact2138 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  propLogic0 _ _ fact2138 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact2097 fact2140
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic61 _ _ _ Shared02.fact384 Shared00.fact248
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact188 fact2142
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(CompactSpace (sp26)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ParacompactSpace (sp57) :=
  propLogic81 _ _ _ Shared02.fact384 Shared00.fact264
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.ContinuumCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ParacompactSpace (sp26) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact2097 Shared01.fact221 fact2145
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : T0Space (sp30) :=
  propLogic113 _ _ _ _ _ fact1949 Shared01.fact639 Shared02.fact261 Shared01.fact658
    («conditional_rule.wedge-t0» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(T1Space (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact659 («conditional_rule.wedge-t1» (X
    := (ℕ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(T2Space (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact660 («conditional_rule.wedge-t2» (X
    := (ℕ)) (Y := (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(T25Space (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact664
    («conditional_rule.wedge-urysohn» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact638
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(RegularSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact650
    («conditional_rule.wedge-regular» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(CompletelyRegularSpace (sp30)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact634
    («conditional_rule.wedge-completely-regular» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : NormalSpace (sp30) :=
  propLogic113 _ _ _ _ _ fact1949 Shared01.fact639 Shared02.fact268 Shared01.fact647
    («conditional_rule.wedge-normal» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : ¬(CompletelyNormalSpace (sp30)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact633
    («conditional_rule.wedge-completely-normal» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact649
    («conditional_rule.wedge-perfectly-normal» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(PreconnectedSpace (sp30)) :=
  propLogic111 _ _ _ _ _ fact1949 Shared01.fact639 Shared03.fact684
    («conditional_rule.wedge-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  propLogic149 _ _ _ _ _ fact1949 Shared01.fact639 Shared03.fact701
    («conditional_rule.wedge-path-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic111 _ _ _ _ _ fact1949 Shared01.fact639 Shared02.fact246
    («conditional_rule.wedge-arc-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : LocallyConnectedSpace (sp30) :=
  propLogic113 _ _ _ _ _ fact1949 Shared01.fact639 Shared02.fact265 Shared01.fact644
    («conditional_rule.wedge-locally-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : LocallyPathConnectedSpace (sp30) :=
  propLogic113 _ _ _ _ _ fact1949 Shared01.fact639 Shared02.fact266 Shared01.fact645
    («conditional_rule.wedge-locally-path-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : TopologyByExample.LocallyArcConnectedSpace (sp30) :=
  propLogic113 _ _ _ _ _ fact1949 Shared01.fact639 Shared02.fact264 Shared01.fact641
    («conditional_rule.wedge-locally-arc-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic0 _ _ fact2157 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic8 _ _ _ fact2160 fact2158 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic149 _ _ _ _ _ fact1949 Shared01.fact639 Shared03.fact707
    («conditional_rule.wedge-strongly-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact662
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact661
    («conditional_rule.wedge-totally-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact663
    («conditional_rule.wedge-totally-separated» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact665
    («conditional_rule.wedge-zero-dimensional» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact654
    («conditional_rule.wedge-scattered» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(DiscreteTopology (sp30)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact637
    («conditional_rule.wedge-discrete» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact646
    («conditional_rule.wedge-metrizable» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared01.fact639 Shared01.fact631
    («conditional_rule.wedge-completely-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic109 _ _ _ _ _ fact1949 Shared01.fact639 Shared03.fact688 Shared01.fact636
    («conditional_rule.wedge-countably-metacompact» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(CompactSpace (sp30)) :=
  propLogic111 _ _ _ _ _ fact1949 Shared01.fact639 Shared03.fact671
    («conditional_rule.wedge-compact» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ParacompactSpace (sp30) :=
  propLogic113 _ _ _ _ _ fact1949 Shared01.fact639 Shared03.fact699 Shared01.fact648
    («conditional_rule.wedge-paracompact» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(T0Space (sp69)) :=
  propLogic97 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(T1Space (sp69)) :=
  propLogic97 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(T2Space (sp69)) :=
  propLogic97 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(T25Space (sp69)) :=
  propLogic97 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  propLogic97 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : RegularSpace (sp69) :=
  propLogic138 _ _ _ Shared00.fact266 Shared03.fact821 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : CompletelyRegularSpace (sp69) :=
  propLogic138 _ _ _ Shared00.fact243 Shared01.fact180 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : NormalSpace (sp69) :=
  propLogic138 _ _ _ Shared00.fact260 Shared01.fact220 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(CompletelyNormalSpace (sp69)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(PerfectlyNormalSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

private theorem condition2187 : Nonempty ℝ := by
  have h4523 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h4523

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2188 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h4524 : Nonempty ℝ := condition2187
  let : Nonempty ℝ := h4524
  have h4525 : Nonempty (WithTopology Bool ⊤) := condition722
  let : Nonempty (WithTopology Bool ⊤) := h4525
  have h4522 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h4522

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(PreconnectedSpace (sp69)) :=
  have _h4521 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4526 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(TopologyByExample.PathPreconnectedSpace (sp69)) :=
  have _h4529 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4530 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(TopologyByExample.ArcConnectedSpace (sp69)) :=
  propLogic0 _ _ fact2190 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : LocallyConnectedSpace (sp69) :=
  propLogic138 _ _ _ Shared02.fact392 Shared01.fact209 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : LocallyPathConnectedSpace (sp69) :=
  propLogic138 _ _ _ Shared02.fact391 Shared01.fact210
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : TopologyByExample.LocallyArcConnectedSpace (sp69) :=
  propLogic138 _ _ _ Shared02.fact390 Shared01.fact205
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic0 _ _ fact2189 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp69)))

private theorem fact2196 : ¬(TopologyByExample.HasCountableDispersionSet (sp69)) :=
  propLogic97 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact2196 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(TopologyByExample.StronglyConnectedSpace (sp69)) :=
  have _h4547 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4548 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2188
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TotallyDisconnectedSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TotallySeparatedSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(ZeroDimensionalSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(DiscreteTopology (sp69)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic138 _ _ _ Shared00.fact248 Shared01.fact190
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ
    × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : ¬(CompactSpace (sp69)) :=
  propLogic97 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ParacompactSpace (sp69) :=
  propLogic138 _ _ _ Shared00.fact264 Shared01.fact222 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ × WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : T0Space (sp76) :=
  propLogic138 _ _ _ Shared01.fact657 Shared01.fact81 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : T1Space (sp76) :=
  propLogic138 _ _ _ Shared02.fact382 Shared01.fact67 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : T2Space (sp76) :=
  propLogic138 _ _ _ Shared02.fact381 Shared01.fact44 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : T25Space (sp76) :=
  propLogic138 _ _ _ Shared00.fact270 Shared00.fact965 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : TopologyByExample.FunctionallyHausdorffSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact254 Shared00.fact945
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : RegularSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact266 Shared03.fact820 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : CompletelyRegularSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact243 Shared03.fact819 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : NormalSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact260 Shared01.fact216 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(CompletelyNormalSpace (sp76)) :=
  propLogic100 _ _ _ Shared02.fact387 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(PerfectlyNormalSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact238 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(PreconnectedSpace (sp76)) :=
  have _h4593 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4594 : Nonempty ℝ := condition2187
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.ContinuumCube)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(TopologyByExample.PathPreconnectedSpace (sp76)) :=
  have _h4597 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4598 : Nonempty ℝ := condition2187
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.ContinuumCube))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologyByExample.ArcConnectedSpace (sp76)) :=
  propLogic0 _ _ fact2221 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : LocallyConnectedSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact392 Shared01.fact207 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : LocallyPathConnectedSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact391 Shared01.fact206
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : TopologyByExample.LocallyArcConnectedSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact390 Shared00.fact954
    («conditional_rule.sum-locally-arc-connected» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic0 _ _ fact2220 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact268 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic12 _ _ _ fact2211 fact2227 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  have _h4615 : Nonempty TopologyByExample.ContinuumCube := condition1493
  have _h4616 : Nonempty ℝ := condition2187
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact267 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact269 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(ZeroDimensionalSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact271 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic100 _ _ _ Shared01.fact653 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(DiscreteTopology (sp76)) :=
  propLogic100 _ _ _ Shared00.fact251 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact239 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact240 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact248 Shared01.fact188
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.ContinuumCube)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(CompactSpace (sp76)) :=
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ParacompactSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact264 Shared01.fact221 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ContinuumCube)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(T0Space (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact807 («conditional_rule.wedge-t0» (X
    := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(T1Space (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact808 («conditional_rule.wedge-t1» (X
    := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ¬(T2Space (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact809 («conditional_rule.wedge-t2» (X
    := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(T25Space (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact813
    («conditional_rule.wedge-urysohn» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact781
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(RegularSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact801
    («conditional_rule.wedge-regular» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact776
    («conditional_rule.wedge-completely-regular» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : NormalSpace (sp34) :=
  propLogic113 _ _ _ _ _ fact1949 Shared00.fact782 Shared02.fact268 Shared00.fact797
    («conditional_rule.wedge-normal» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : CompletelyNormalSpace (sp34) :=
  propLogic109 _ _ _ _ _ fact1949 Shared00.fact782 Shared02.fact250 Shared00.fact775
    («conditional_rule.wedge-completely-normal» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact800
    («conditional_rule.wedge-perfectly-normal» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(PreconnectedSpace (sp34)) :=
  propLogic111 _ _ _ _ _ fact1949 Shared00.fact782 Shared03.fact684
    («conditional_rule.wedge-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ fact1949 Shared00.fact782 Shared03.fact701
    («conditional_rule.wedge-path-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic111 _ _ _ _ _ fact1949 Shared00.fact782 Shared02.fact246
    («conditional_rule.wedge-arc-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : LocallyConnectedSpace (sp34) :=
  propLogic113 _ _ _ _ _ fact1949 Shared00.fact782 Shared02.fact265 Shared00.fact793
    («conditional_rule.wedge-locally-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : LocallyPathConnectedSpace (sp34) :=
  propLogic113 _ _ _ _ _ fact1949 Shared00.fact782 Shared02.fact266 Shared00.fact795
    («conditional_rule.wedge-locally-path-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : TopologyByExample.LocallyArcConnectedSpace (sp34) :=
  propLogic113 _ _ _ _ _ fact1949 Shared00.fact782 Shared02.fact264 Shared00.fact788
    («conditional_rule.wedge-locally-arc-connected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic0 _ _ fact2250 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic8 _ _ _ fact2253 fact2251 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic149 _ _ _ _ _ fact1949 Shared00.fact782 Shared03.fact707
    («conditional_rule.wedge-strongly-connected» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact811
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact810
    («conditional_rule.wedge-totally-disconnected» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact812
    («conditional_rule.wedge-totally-separated» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension
    (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact814
    («conditional_rule.wedge-zero-dimensional» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ
    × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact805
    («conditional_rule.wedge-scattered» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(DiscreteTopology (sp34)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact780
    («conditional_rule.wedge-discrete» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic112 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact796
    («conditional_rule.wedge-metrizable» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic173 _ _ _ _ _ fact1949 Shared00.fact782 Shared00.fact771
    («conditional_rule.wedge-completely-metrizable» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : TopologyByExample.CountablyMetacompactSpace (sp34) :=
  propLogic109 _ _ _ _ _ fact1949 Shared00.fact782 Shared03.fact688 Shared00.fact779
    («conditional_rule.wedge-countably-metacompact» (X := (ℕ)) (Y :=
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(CompactSpace (sp34)) :=
  propLogic111 _ _ _ _ _ fact1949 Shared00.fact782 Shared03.fact671
    («conditional_rule.wedge-compact» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ParacompactSpace (sp34) :=
  propLogic113 _ _ _ _ _ fact1949 Shared00.fact782 Shared03.fact699 Shared00.fact798
    («conditional_rule.wedge-paracompact» (X := (ℕ)) (Y := (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : T0Space (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact81 Shared01.fact658
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(T1Space (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact659
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ¬(T2Space (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact660
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(T25Space (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact664
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact638
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(RegularSpace (sp31)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact650
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact634
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : NormalSpace (sp31) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact216 Shared01.fact647
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact639 Shared01.fact633
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.ContinuumCube))))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard03
