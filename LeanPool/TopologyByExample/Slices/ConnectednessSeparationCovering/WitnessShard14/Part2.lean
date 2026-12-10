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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard14.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : PreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : TopologyByExample.TotallyPathDisconnectedSpace (sp63) :=
  propLogic3 _ _ Shared02.fact1121 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  have _h2289 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic24 _ _ Shared02.fact1097 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(Subsingleton (sp63)) :=
  propLogic1 _ _ fact1111 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  propLogic2 _ _ _ fact1110 fact1112 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact1113 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic28 _ _ Shared02.fact1126 («conditional_rule.pathless-cone-locally-connected-reflection»
    (X := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic1 _ _ fact1115 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact1116 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact1111 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(CountablyCompactSpace TopologyByExample.RudinDowker.Space) :=
  propLogic0 _ _ Shared02.fact1113 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(∀ s : Set TopologyByExample.RudinDowker.Space, s.Infinite → ∃ x,
    AccPt x (𝓟 s)) :=
  propLogic7 _ _ _ Shared02.fact1105 fact1119 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.RudinDowker.Space)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.RudinDowker.Space) :=
  propLogic27 _ _ _ Shared02.fact1104 fact1120 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(TopologyByExample.PseudocompactSpace (sp63)) :=
  propLogic28 _ _ fact1121 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  propLogic1 _ _ fact1122 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(WeaklyLocallyCompactSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact1099
    («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ fact1124 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic9 _ _ _ fact1109 fact1125 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic1 _ _ fact1126 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(IndiscreteTopology (sp63)) :=
  propLogic0 _ _ fact1108 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic9 _ _ _ fact1109 fact1128 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic8 _ _ _ fact1100 fact1126 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic0 _ _ fact1108 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic0 _ _ fact1131 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologyByExample.CountablyMetacompactSpace (sp63)) :=
  propLogic28 _ _ Shared02.fact1114
    («conditional_rule.pathless-cone-countably-metacompact-reflection» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(CompactSpace (sp63)) :=
  propLogic23 _ _ Shared02.fact1099 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(ParacompactSpace (sp63)) :=
  propLogic23 _ _ Shared02.fact1127 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : T0Space (sp34) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact202 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : T1Space (sp34) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact183 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(T2Space (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(T25Space (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(RegularSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(NormalSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : PreconnectedSpace (sp34) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact189 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(TopologyByExample.PathPreconnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : LocallyConnectedSpace (sp34) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact199 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  have _h2370 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition463
  propLogic69 _ _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact189 Shared02.fact1072
    Shared02.fact196 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact1152 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact1093
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : TopologyByExample.TotallyPathDisconnectedSpace (sp34) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact207 Shared02.fact1083
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(DiscreteTopology (sp34)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.CountablyMetacompactSpace (sp34)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(CompactSpace (sp34)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact1063
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(ParacompactSpace (sp34)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared02.fact1080 Shared02.fact1087
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : T0Space (sp27) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact839 Shared02.fact1077
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : T1Space (sp27) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact799 Shared02.fact1069
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : T2Space (sp27) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact798 Shared02.fact1059
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(T25Space (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(RegularSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(NormalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact809
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : PreconnectedSpace (sp27) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact820 Shared02.fact1072
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : ¬(TopologyByExample.PathPreconnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : LocallyConnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact826 Shared02.fact1086
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  have _h2431 : Nontrivial TopologyByExample.RudinBernsteinSpace := condition463
  propLogic69 _ _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact820 Shared02.fact1072
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic1 _ _ fact1182 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact1093
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : TopologyByExample.TotallyPathDisconnectedSpace (sp27) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact800 Shared02.fact1083
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(DiscreteTopology (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(TopologyByExample.CountablyMetacompactSpace (sp27)) :=
  propLogic71 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared02.fact1060
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(CompactSpace (sp27)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(ParacompactSpace (sp27)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared02.fact1080 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact363 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RudinBernsteinSpace) :=
  propLogic85 _ _ _ _ Shared02.fact1059 Shared02.fact1086 fact408 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RudinBernsteinSpace) :=
  propLogic103 _ _ _ _ _ Shared02.fact1077 Shared02.fact1068 Shared02.fact1086 Shared02.fact1064
    (fun _ _ _ _ ↦
    «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X :=
    (TopologyByExample.RudinBernsteinSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : TotallyDisconnectedSpace TopologyByExample.ScottArensSquare :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : T1Space TopologyByExample.ScottArensSquare :=
  propLogic3 _ _ fact1199 (fun _ ↦ «conditional_rule.totally-disconnected-implies-t1» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : T0Space TopologyByExample.ScottArensSquare :=
  propLogic3 _ _ fact1200 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : T0Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact1115 fact1201 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1203 : T1Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact1105 fact1200 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : T25Space TopologyByExample.ScottArensSquare :=
    TopologyByExample.ScottArensSquare.instT25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : T2Space TopologyByExample.ScottArensSquare :=
  propLogic3 _ _ fact1204 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : T2Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact1097 fact1205 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : T25Space (sp49) :=
  propLogic138 _ _ _ Shared02.fact1131 fact1204 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScottArensSquare) :=
    TopologyByExample.ScottArensSquare.not_functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic97 _ _ _ fact1208 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

private theorem fact1210 : SecondCountableTopology TopologyByExample.ScottArensSquare :=
    inferInstance

private theorem fact1211 : TopologyByExample.SigmaLocallyFiniteBase
    TopologyByExample.ScottArensSquare :=
  propLogic4 _ _ fact1210 (fun _ ↦
    «conditional_rule.second-countable-implies-sigma-locally-finite-base» (X :=
    (TopologyByExample.ScottArensSquare)))

private theorem fact1212 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic1 _ _ fact1208 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1212 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : ¬(RegularSpace TopologyByExample.ScottArensSquare) :=
  propLogic257 _ _ _ _ fact1201 fact1211 fact1213 (fun _ _ _ ↦
    «conditional_rule.regular-t0-sigma-locally-finite-base-implies-metrizable» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : ¬(RegularSpace (sp49)) :=
  propLogic97 _ _ _ fact1214 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : ¬(CompletelyRegularSpace TopologyByExample.ScottArensSquare) :=
  propLogic38 _ _ _ fact1201 fact1208 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : ¬(CompletelyRegularSpace (sp49)) :=
  propLogic97 _ _ _ fact1216 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

private theorem fact1218 : Countable TopologyByExample.ScottArensSquare := inferInstance

private theorem fact1219 : SigmaCompactSpace TopologyByExample.ScottArensSquare :=
  propLogic4 _ _ fact1218 (fun _ ↦ «conditional_rule.countable-implies-sigma-compact» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : ¬(TotallySeparatedSpace TopologyByExample.ScottArensSquare) :=
  propLogic1 _ _ fact1208 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(ZeroDimensionalSpace TopologyByExample.ScottArensSquare) :=
  propLogic48 _ _ _ fact1201 fact1220 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(NormalSpace TopologyByExample.ScottArensSquare) :=
  propLogic144 _ _ _ _ _ fact1205 fact1219 fact1199 fact1221 (fun _ _ _ _ ↦
    «conditional_rule.normal-hausdorff-sigma-compact-totally-disconnected-implies-zero-dimensional»
    (X := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(NormalSpace (sp49)) :=
  propLogic97 _ _ _ fact1222 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(CompletelyNormalSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

private theorem condition1226 : Nonempty TopologyByExample.ScottArensSquare := by
  have h2511 : Nonempty TopologyByExample.ScottArensSquare := ⟨⟨TopologyByExample.ArensPlane.mk 0
    0, TopologyByExample.ScottArensSquare.isArensSet.left_mem⟩⟩
  exact h2511

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(PreconnectedSpace (sp49)) :=
  have _h2510 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  have _h2512 : Nonempty TopologyByExample.ScottArensSquare := condition1226
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  have _h2515 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  have _h2516 : Nonempty TopologyByExample.ScottArensSquare := condition1226
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic0 _ _ fact1228 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(LocallyConnectedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1126 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1122 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1123 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1227 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1233 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  have _h2531 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  have _h2532 : Nonempty TopologyByExample.ScottArensSquare := condition1226
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ScottArensSquare :=
  propLogic4 _ _ fact1199 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : TopologyByExample.TotallyPathDisconnectedSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact1121 fact1236 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : TotallyDisconnectedSpace (sp49) :=
  propLogic138 _ _ _ Shared02.fact1130 fact1199 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic97 _ _ _ fact1220 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic97 _ _ _ fact1221 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(DiscreteTopology (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1110 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1102 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(TopologyByExample.CountablyMetacompactSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(CompactSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1099 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(ParacompactSpace (sp49)) :=
  propLogic100 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : T0Space (sp65) :=
  propLogic138 _ _ _ Shared03.fact998 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : T1Space (sp65) :=
  propLogic138 _ _ _ Shared03.fact993 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : T2Space (sp65) :=
  propLogic138 _ _ _ Shared03.fact954 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : T25Space (sp65) :=
  propLogic138 _ _ _ Shared03.fact1002 Shared02.fact1131 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : TopologyByExample.FunctionallyHausdorffSpace (sp65) :=
  propLogic138 _ _ _ Shared03.fact978 Shared02.fact1116
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : RegularSpace (sp65) :=
  propLogic138 _ _ _ Shared03.fact991 Shared02.fact1124 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : ¬(NormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(PreconnectedSpace (sp65)) :=
  have _h2579 : Nonempty TopologyByExample.Mysior := condition18
  have _h2580 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h2583 : Nonempty TopologyByExample.Mysior := condition18
  have _h2584 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1259 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact982 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared00.fact703 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic100 _ _ _ Shared00.fact701 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact1258 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1264 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h2599 : Nonempty TopologyByExample.Mysior := condition18
  have _h2600 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : TopologyByExample.TotallyPathDisconnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared03.fact952 Shared02.fact1121
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : TotallyDisconnectedSpace (sp65) :=
  propLogic138 _ _ _ Shared03.fact951 Shared02.fact1130
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : TotallySeparatedSpace (sp65) :=
  propLogic138 _ _ _ Shared03.fact950 Shared02.fact1129 («conditional_rule.sum-totally-separated»
    (X := (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic100 _ _ _ Shared00.fact715 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic97 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(DiscreteTopology (sp65)) :=
  propLogic100 _ _ _ Shared03.fact981 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic100 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic100 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TopologyByExample.CountablyMetacompactSpace (sp65)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(CompactSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact961 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(ParacompactSpace (sp65)) :=
  propLogic100 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(T0Space (sp68)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(T1Space (sp68)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(T2Space (sp68)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(T25Space (sp68)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : RegularSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact1124 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : CompletelyRegularSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact681 Shared02.fact1107 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : NormalSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact696 Shared02.fact1104 («conditional_rule.sum-normal» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(CompletelyNormalSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(PreconnectedSpace (sp68)) :=
  have _h2645 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h2646 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  have _h2649 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h2650 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact1289 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1126 («conditional_rule.sum-locally-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1122 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  propLogic0 _ _ fact1288 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact1294 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  have _h2665 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h2666 : Nonempty TopologyByExample.RudinDowker.Space := condition77
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ZeroDimensionalSpace (sp68) :=
  propLogic137 _ _ _ Shared03.fact680 Shared02.fact1125 («conditional_rule.sum-zero-dimensional» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(DiscreteTopology (sp68)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TopologyByExample.CountablyMetacompactSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(CompactSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1099 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(ParacompactSpace (sp68)) :=
  propLogic93 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.RudinDowker.Space) :=
  propLogic0 _ _ Shared02.fact1112 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.RudinDowker.Space) :=
  propLogic1 _ _ fact1308 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : T0Space (sp37) :=
  propLogic178 _ _ fact148 fact148 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(T1Space (sp37)) :=
  propLogic179 _ _ fact153 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(T2Space TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact153 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(T2Space (sp37)) :=
  propLogic179 _ _ fact1312 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(T25Space TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact1312 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(T25Space (sp37)) :=
  propLogic179 _ _ fact1314 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact1314 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic179 _ _ fact1316 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(RegularSpace (sp37)) :=
  propLogic179 _ _ fact155 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic179 _ _ fact157 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : NormalSpace (sp37) :=
  propLogic178 _ _ fact159 fact159 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic179 _ _ fact161 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic179 _ _ fact163 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(PreconnectedSpace (sp37)) :=
  have _h2721 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  have _h2722 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  have _h2725 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  have _h2726 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic0 _ _ fact1324 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic179 _ _ fact170 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic179 _ _ fact172 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact172 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic179 _ _ fact1328 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic0 _ _ fact1323 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact1330 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  have _h2743 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  have _h2744 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact153 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic179 _ _ fact1333 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic179 _ _ fact152 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TotallySeparatedSpace TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact152 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic179 _ _ fact1336 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic179 _ _ fact182 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : TopologyByExample.ScatteredSpace (sp37) :=
  propLogic178 _ _ fact147 fact147 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(DiscreteTopology TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact170 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(DiscreteTopology (sp37)) :=
  propLogic179 _ _ fact1340 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact163 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic179 _ _ fact1342 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact1342 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic179 _ _ fact1344 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TopologyByExample.CountablyMetacompactSpace (sp37)) :=
  propLogic179 _ _ fact188 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(CompactSpace (sp37)) :=
  propLogic179 _ _ fact190 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(ParacompactSpace (sp37)) :=
  propLogic179 _ _ fact192 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)) (Y :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : T0Space (sp45) :=
  propLogic5 _ _ _ Shared03.fact533 fact148 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

private theorem condition1350 : Nonempty TopologyByExample.KhalimskyLine := by
  have h2781 : Nonempty TopologyByExample.KhalimskyLine := inferInstance
  exact h2781

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(T1Space (sp45)) :=
  have _h2782 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2783 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact550 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(T2Space (sp45)) :=
  have _h2786 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2787 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact529 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : ¬(T25Space (sp45)) :=
  have _h2790 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2791 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact553 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  have _h2794 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2795 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact534 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(RegularSpace (sp45)) :=
  have _h2798 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2799 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact548 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(CompletelyRegularSpace (sp45)) :=
  have _h2802 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2803 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact535 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(NormalSpace (sp45)) :=
  have _h2806 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic28 _ _ Shared03.fact528 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(CompletelyNormalSpace (sp45)) :=
  have _h2809 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic28 _ _ Shared03.fact532 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(PerfectlyNormalSpace (sp45)) :=
  have _h2812 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic28 _ _ Shared03.fact547 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : PreconnectedSpace (sp45) :=
  propLogic5 _ _ _ Shared03.fact524 fact149 (fun _ _ ↦ «conditional_rule.product-connected.forward»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h2817 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2818 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic97 _ _ _ fact167 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact1361 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(LocallyConnectedSpace (sp45)) :=
  have _h2823 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2824 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic97 _ _ _ fact170 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(LocallyPathConnectedSpace (sp45)) :=
  have _h2827 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2828 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic97 _ _ _ fact172 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact1364 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic167 _ _ _ Shared03.fact518 fact151
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact1366 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h2837 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2838 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic97 _ _ _ fact166 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  have _h2841 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2842 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact551 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(TotallyDisconnectedSpace (sp45)) :=
  have _h2845 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2846 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact549 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(TotallySeparatedSpace (sp45)) :=
  have _h2849 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2850 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact552 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(ZeroDimensionalSpace (sp45)) :=
  have _h2853 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2854 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact554 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : TopologyByExample.ScatteredSpace (sp45) :=
  propLogic5 _ _ _ Shared03.fact516 fact147 (fun _ _ ↦ «conditional_rule.product-scattered.forward»
    (X := (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(DiscreteTopology (sp45)) :=
  have _h2859 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic28 _ _ Shared03.fact538 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  have _h2862 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2863 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact530 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  have _h2866 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2867 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact531 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(TopologyByExample.CountablyMetacompactSpace (sp45)) :=
  have _h2870 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  propLogic28 _ _ fact188 («conditional_rule.product-countably-metacompact-second-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(CompactSpace (sp45)) :=
  have _h2873 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  have _h2874 : Nonempty TopologyByExample.ScatteredOmegaOneNatTail := condition141
  propLogic100 _ _ _ Shared03.fact522 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(ParacompactSpace (sp45)) :=
  have _h2877 : Nonempty TopologyByExample.KhalimskyLine := condition1350
  propLogic28 _ _ fact192 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.KhalimskyLine)) (Y := (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic0 _ _ fact167 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScatteredOmegaOneNatTail) :=
  propLogic1 _ _ fact150 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneNatTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : T0Space (sp52) :=
  propLogic137 _ _ _ Shared02.fact1182 Shared03.fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : T1Space (sp52) :=
  propLogic137 _ _ _ Shared02.fact1181 Shared03.fact1133 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(T2Space (sp52)) :=
  propLogic68 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(T25Space (sp52)) :=
  propLogic68 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic68 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(RegularSpace (sp52)) :=
  propLogic68 _ _ _ Shared02.fact1175 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic68 _ _ _ Shared02.fact1176 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(NormalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1113 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1119 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1130 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

private theorem condition1392 : Nonempty TopologyByExample.TwoLimitSequence := by
  have h2904 : Nonempty TopologyByExample.TwoLimitSequence :=
    ⟨TopologyByExample.TwoLimitSequence.nat 0⟩
  exact h2904

private theorem condition1393 : Nonempty TopologyByExample.SolomonScattered := by
  have h2906 : Nonempty TopologyByExample.SolomonScattered := inferInstance
  exact h2906

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(PreconnectedSpace (sp52)) :=
  have _h2905 : Nonempty TopologyByExample.TwoLimitSequence := condition1392
  have _h2907 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.TwoLimitSequence))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h2910 : Nonempty TopologyByExample.TwoLimitSequence := condition1392
  have _h2911 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact1395 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(LocallyConnectedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1127 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1128 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1125 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact1394 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic1 _ _ fact1400 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h2926 : Nonempty TopologyByExample.TwoLimitSequence := condition1392
  have _h2927 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : TopologyByExample.TotallyPathDisconnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact1184 Shared03.fact1134
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.TwoLimitSequence))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : TotallyDisconnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact1183 Shared03.fact1126
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.TwoLimitSequence)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic68 _ _ _ Shared02.fact1185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1116 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : TopologyByExample.ScatteredSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact1180 Shared03.fact1115 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(DiscreteTopology (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1123 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1117 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1118 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(TopologyByExample.CountablyMetacompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(CompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1114 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(ParacompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact1129 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (TopologyByExample.SolomonScattered)))

private theorem fact1414 : TopologyByExample.ScatteredSpace
    TopologyByExample.StationaryGraph.SpaceNotTS := inferInstance

private theorem fact1415 : T0Space TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic4 _ _ fact1414 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : T0Space (sp17) :=
  propLogic158 _ _ _ fact1415 Shared02.fact1167 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1417 : T2Space TopologyByExample.StationaryGraph.SpaceNotTS := inferInstance

private theorem fact1418 : T1Space TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic3 _ _ fact1417 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : T1Space (sp17) :=
  propLogic158 _ _ _ fact1418 Shared02.fact1168 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : T2Space (sp17) :=
  propLogic158 _ _ _ fact1417 Shared02.fact1169 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1421 : NormalSpace TopologyByExample.StationaryGraph.SpaceNotTS := inferInstance

private theorem fact1422 : R0Space TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic3 _ _ fact1418 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1423 : CompletelyRegularSpace TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic5 _ _ _ fact1421 fact1422 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1424 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic6 _ _ _ fact1423 fact1415 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1425 : T25Space TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic4 _ _ fact1424 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : T25Space (sp17) :=
  propLogic158 _ _ _ fact1425 Shared02.fact1173 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : TopologyByExample.FunctionallyHausdorffSpace (sp17) :=
  propLogic158 _ _ _ fact1424 Shared02.fact1162 («conditional_rule.sum-functionally-hausdorff» (X
    := (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1428 : RegularSpace TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic4 _ _ fact1423 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : RegularSpace (sp17) :=
  propLogic158 _ _ _ fact1428 Shared02.fact1165 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : CompletelyRegularSpace (sp17) :=
  propLogic158 _ _ _ fact1423 Shared02.fact1160 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : NormalSpace (sp17) :=
  propLogic158 _ _ _ fact1421 Shared02.fact1163 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1432 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic157 _ _ _ Shared02.fact1159 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic157 _ _ _ Shared02.fact1164 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem condition1434 : Nonempty TopologyByExample.StationaryGraph.SpaceNotTS := by
  have h2986 : Nonempty TopologyByExample.StationaryGraph.SpaceNotTS := inferInstance
  exact h2986

private theorem condition1435 : Nonempty TopologyByExample.Balogh.Space := by
  have h2989 : Nonempty TopologyByExample.Balogh.Space := inferInstance
  exact h2989

private theorem condition1436 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := by
  have h2990 : Nonempty TopologyByExample.Balogh.Space := condition1435
  let : Nonempty TopologyByExample.Balogh.Space := h2990
  have h2988 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := inferInstance
  exact h2988

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(PreconnectedSpace (sp17)) :=
  have _h2987 : Nonempty TopologyByExample.StationaryGraph.SpaceNotTS := condition1434
  have _h2991 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := condition1436
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(TopologyByExample.PathPreconnectedSpace (sp17)) :=
  have _h2994 : Nonempty TopologyByExample.StationaryGraph.SpaceNotTS := condition1434
  have _h2995 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := condition1436
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic0 _ _ fact1438 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp17)))

private theorem fact1440 : TotallyDisconnectedSpace TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic41 _ _ _ fact1414 fact1418 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1441 : ¬(TotallySeparatedSpace TopologyByExample.StationaryGraph.SpaceNotTS)
    := TopologyByExample.StationaryGraph.SpaceNotTS.not_totallySeparatedSpace

private theorem fact1442 : ¬(ExtremallyDisconnected TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic8 _ _ _ fact1417 fact1441 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-t2-implies-totally-separated» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1443 : ¬(DiscreteTopology TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic0 _ _ fact1442 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X
    := (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1444 : ¬(LocallyConnectedSpace TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic39 _ _ _ fact1440 fact1443 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(LocallyConnectedSpace (sp17)) :=
  propLogic159 _ _ _ fact1444 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1446 : ¬(LocallyPathConnectedSpace
    TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic1 _ _ fact1444 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic159 _ _ _ fact1446 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1448 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic39 _ _ _ fact1414 fact1443 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic159 _ _ _ fact1448 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic0 _ _ fact1437 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact1450 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  have _h3022 : Nonempty TopologyByExample.StationaryGraph.SpaceNotTS := condition1434
  have _h3023 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := condition1436
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1453 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.StationaryGraph.SpaceNotTS :=
  propLogic4 _ _ fact1440 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : TopologyByExample.TotallyPathDisconnectedSpace (sp17) :=
  propLogic158 _ _ _ fact1453 Shared02.fact1171 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : TotallyDisconnectedSpace (sp17) :=
  propLogic158 _ _ _ fact1440 Shared02.fact1170 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic159 _ _ _ fact1441 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1457 : ¬(ZeroDimensionalSpace TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic48 _ _ _ fact1415 fact1441 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic159 _ _ _ fact1457 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : TopologyByExample.ScatteredSpace (sp17) :=
  propLogic158 _ _ _ fact1414 Shared02.fact1166 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(DiscreteTopology (sp17)) :=
  propLogic159 _ _ _ fact1443 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1461 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic12 _ _ _ fact1414 fact1457 (fun _ _ ↦
    «conditional_rule.scattered-metrizable-implies-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic159 _ _ _ fact1461 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1463 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic0 _ _ fact1461 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic159 _ _ _ fact1463 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic157 _ _ _ Shared02.fact1161 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1466 : ¬(SigmaCompactSpace TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic224 _ _ _ _ _ fact1421 fact1417 fact1440 fact1457 (fun _ _ _ _ ↦
    «conditional_rule.normal-hausdorff-sigma-compact-totally-disconnected-implies-zero-dimensional»
    (X := (TopologyByExample.StationaryGraph.SpaceNotTS)))

private theorem fact1467 : ¬(CompactSpace TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic0 _ _ fact1466 (fun _ ↦ «conditional_rule.compact-implies-sigma-compact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(CompactSpace (sp17)) :=
  propLogic159 _ _ _ fact1467 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact1469 : ¬(ParacompactSpace TopologyByExample.StationaryGraph.SpaceNotTS) :=
  propLogic145 _ _ _ _ fact1417 fact1414 fact1457 (fun _ _ _ ↦
    «conditional_rule.paracompact-t2-scattered-implies-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(ParacompactSpace (sp17)) :=
  propLogic159 _ _ _ fact1469 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : T0Space (sp51) :=
  propLogic138 _ _ _ Shared03.fact512 Shared03.fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : T1Space (sp51) :=
  propLogic138 _ _ _ Shared03.fact513 Shared03.fact1133 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : T2Space (sp51) :=
  propLogic138 _ _ _ Shared03.fact490 Shared03.fact1112 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : T25Space (sp51) :=
  propLogic138 _ _ _ Shared03.fact514 Shared03.fact1135 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic138 _ _ _ Shared03.fact506 Shared03.fact1124
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.IrregularLattice)) (Y
    := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(RegularSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact486 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(CompletelyRegularSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact495 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(NormalSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact497 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact498 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact511 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

private theorem condition1481 : Nonempty TopologyByExample.IrregularLattice := by
  have h3082 : Nonempty TopologyByExample.IrregularLattice :=
    ⟨TopologyByExample.IrregularLattice.corner⟩
  exact h3082

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : ¬(PreconnectedSpace (sp51)) :=
  have _h3083 : Nonempty TopologyByExample.IrregularLattice := condition1481
  have _h3084 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IrregularLattice))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : ¬(TopologyByExample.PathPreconnectedSpace (sp51)) :=
  have _h3087 : Nonempty TopologyByExample.IrregularLattice := condition1481
  have _h3088 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact1483 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(LocallyConnectedSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact508 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact510 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact507 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic0 _ _ fact1482 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1489 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1488 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h3103 : Nonempty TopologyByExample.IrregularLattice := condition1481
  have _h3104 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : TopologyByExample.TotallyPathDisconnectedSpace (sp51) :=
  propLogic138 _ _ _ Shared03.fact509 Shared03.fact1134
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.IrregularLattice))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : TotallyDisconnectedSpace (sp51) :=
  propLogic138 _ _ _ Shared03.fact494 Shared03.fact1126
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : TotallySeparatedSpace (sp51) :=
  propLogic138 _ _ _ Shared03.fact489 Shared03.fact1111 («conditional_rule.sum-totally-separated»
    (X := (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact496 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : TopologyByExample.ScatteredSpace (sp51) :=
  propLogic138 _ _ _ Shared03.fact492 Shared03.fact1115 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(DiscreteTopology (sp51)) :=
  propLogic100 _ _ _ Shared03.fact505 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact487 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact488 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(TopologyByExample.CountablyMetacompactSpace (sp51)) :=
  propLogic97 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(CompactSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact484 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(ParacompactSpace (sp51)) :=
  propLogic100 _ _ _ Shared03.fact503 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : T0Space (sp66) :=
  propLogic138 _ _ _ Shared03.fact998 Shared03.fact1132 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : T1Space (sp66) :=
  propLogic138 _ _ _ Shared03.fact993 Shared03.fact1133 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : T2Space (sp66) :=
  propLogic138 _ _ _ Shared03.fact954 Shared03.fact1112 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : T25Space (sp66) :=
  propLogic138 _ _ _ Shared03.fact1002 Shared03.fact1135 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : TopologyByExample.FunctionallyHausdorffSpace (sp66) :=
  propLogic138 _ _ _ Shared03.fact978 Shared03.fact1124
    («conditional_rule.sum-functionally-hausdorff» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : RegularSpace (sp66) :=
  propLogic138 _ _ _ Shared03.fact991 Shared03.fact1131 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(CompletelyRegularSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(NormalSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : ¬(PreconnectedSpace (sp66)) :=
  have _h3149 : Nonempty TopologyByExample.Mysior := condition18
  have _h3150 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h3153 : Nonempty TopologyByExample.Mysior := condition18
  have _h3154 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1513 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(LocallyConnectedSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact982 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact703 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact701 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact1512 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic1 _ _ fact1518 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h3169 : Nonempty TopologyByExample.Mysior := condition18
  have _h3170 : Nonempty TopologyByExample.SolomonScattered := condition1393
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : TopologyByExample.TotallyPathDisconnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared03.fact952 Shared03.fact1134
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : TotallyDisconnectedSpace (sp66) :=
  propLogic138 _ _ _ Shared03.fact951 Shared03.fact1126
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.Mysior)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : TotallySeparatedSpace (sp66) :=
  propLogic138 _ _ _ Shared03.fact950 Shared03.fact1111 («conditional_rule.sum-totally-separated»
    (X := (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact715 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : TopologyByExample.ScatteredSpace (sp66) :=
  propLogic138 _ _ _ Shared00.fact700 Shared03.fact1115 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(DiscreteTopology (sp66)) :=
  propLogic100 _ _ _ Shared03.fact981 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic100 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(TopologyByExample.CountablyMetacompactSpace (sp66)) :=
  propLogic97 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : ¬(CompactSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact961 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(ParacompactSpace (sp66)) :=
  propLogic100 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(PreconnectedSpace TopologyByExample.SolomonScattered) :=
  propLogic38 _ _ _ Shared03.fact1126 Shared03.fact1123 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SolomonScattered) :=
  propLogic1 _ _ fact1532 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.SolomonScattered)))

private theorem fact1534 : ¬(Subsingleton TopologyByExample.SolomonScattered) :=
  propLogic1 _ _ Shared03.fact1123 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SolomonScattered) :=
  propLogic8 _ _ _ Shared03.fact1115 fact1534 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.SolomonScattered) :=
  propLogic0 _ _ fact1532 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SolomonScattered) :=
  propLogic1 _ _ fact1536 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.SolomonScattered)))

private theorem fact1538 : ¬(IndiscreteTopology TopologyByExample.SolomonScattered) :=
  propLogic0 _ _ Shared03.fact1116 (fun _ ↦ «conditional_rule.indiscrete-implies-zero-dimensional»
    (X := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SolomonScattered) :=
  propLogic48 _ _ _ Shared03.fact1120 fact1538 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.SolomonScattered)))

private theorem condition1540 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := by
  have h3212 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := inferInstance
  exact h3212

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(T0Space (sp58)) :=
  have _h3211 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3213 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(T1Space (sp58)) :=
  have _h3216 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3217 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(T2Space (sp58)) :=
  have _h3220 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3221 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(T25Space (sp58)) :=
  have _h3224 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3225 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  have _h3228 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3229 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.product-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : TopologyByExample.ScatteredSpace
    TopologyByExample.ScatteredOmegaOneInterval :=
    TopologyByExample.ScatteredOmegaOneInterval.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : T0Space TopologyByExample.ScatteredOmegaOneInterval :=
  propLogic4 _ _ fact1546 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : PreconnectedSpace TopologyByExample.ScatteredOmegaOneInterval :=
    TopologyByExample.ScatteredOmegaOneInterval.preconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
    TopologyByExample.ScatteredOmegaOneInterval.not_biconnectedSpace

private theorem fact1550 : ¬(Subsingleton TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1549 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(TotallyDisconnectedSpace TopologyByExample.ScatteredOmegaOneInterval)
    :=
  propLogic9 _ _ _ fact1548 fact1550 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(T1Space TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic11 _ _ _ fact1546 fact1551 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem fact1553 : ¬(R0Space TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic8 _ _ _ fact1547 fact1552 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(RegularSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1553 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(RegularSpace (sp58)) :=
  have _h3244 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3245 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1554 («conditional_rule.product-regular» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(CompletelyRegularSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1554 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(CompletelyRegularSpace (sp58)) :=
  have _h3250 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3251 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1556 («conditional_rule.product-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : NormalSpace TopologyByExample.ScatteredOmegaOneInterval :=
    TopologyByExample.ScatteredOmegaOneInterval.normalSpace

private theorem fact1559 : CountablyCompactSpace TopologyByExample.ScatteredOmegaOneInterval :=
    TopologyByExample.ScatteredOmegaOneInterval.countablyCompactSpace

private theorem fact1560 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ScatteredOmegaOneInterval :=
  propLogic4 _ _ fact1559 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : NormalSpace (sp58) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared03.fact689 Shared03.fact704 Shared03.fact825 fact1558
    fact1560 («conditional_rule.product-normal-compact-regular-second-countable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(CompletelyNormalSpace TopologyByExample.ScatteredOmegaOneInterval) :=
    TopologyByExample.ScatteredOmegaOneInterval.not_completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(CompletelyNormalSpace (sp58)) :=
  have _h3258 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact1562 («conditional_rule.product-completely-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(PerfectlyNormalSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1562 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h3263 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact1564 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : PreconnectedSpace (sp58) :=
  propLogic49 _ _ _ Shared03.fact615 fact1548 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
    TopologyByExample.ScatteredOmegaOneInterval.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic8 _ _ _ fact1546 fact1567 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  have _h3270 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3271 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1568 («conditional_rule.product-path-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact1569 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(LocallyConnectedSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic212 _ _ _ _ fact1548 fact1546 fact1567 (fun _ _ _ ↦
    «conditional_rule.connected-locally-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(LocallyConnectedSpace (sp58)) :=
  have _h3278 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3279 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1571 («conditional_rule.product-locally-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(LocallyPathConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1571 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(LocallyPathConnectedSpace (sp58)) :=
  have _h3284 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3285 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1573 («conditional_rule.product-locally-path-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic0 _ _ fact1574 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic194 _ _ _ Shared03.fact597 fact1550
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact1576 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  have _h3294 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3295 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1567 («conditional_rule.product-strongly-connected» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  have _h3298 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3299 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h3302 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3303 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.product-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h3306 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3307 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.product-totally-separated» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : ¬(CompactSpace TopologyByExample.ScatteredOmegaOneInterval) :=
    TopologyByExample.CompactParacompactProfiles.scatteredOmegaOneInterval_not_compactSpace

private theorem fact1583 : ¬(IndiscreteTopology TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1582 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(ZeroDimensionalSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic9 _ _ _ fact1548 fact1583 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h3314 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3315 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1584 («conditional_rule.product-zero-dimensional» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  have _h3318 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3319 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.product-scattered» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(DiscreteTopology (sp58)) :=
  have _h3322 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic28 _ _ Shared03.fact656 («conditional_rule.product-discrete-first-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  have _h3325 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3326 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.product-metrizable» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  have _h3329 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3330 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.product-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ScatteredOmegaOneInterval :=
  propLogic3 _ _ fact1560 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 fact1590
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(CompactSpace (sp58)) :=
  have _h3337 : Nonempty (WithTopology Bool ⊤) := condition140
  have _h3338 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic93 _ _ _ fact1582 («conditional_rule.product-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(ParacompactSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic10 _ _ _ fact1559 fact1582 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(ParacompactSpace (sp58)) :=
  have _h3343 : Nonempty (WithTopology Bool ⊤) := condition140
  propLogic28 _ _ fact1593 («conditional_rule.product-paracompact-second-factor» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem fact1595 : TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(T0Space (sp21)) :=
  propLogic47 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(T1Space (sp21)) :=
  propLogic1 _ _ fact1596 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp21)))

private theorem fact1598 : TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic45 _ _ _ fact1595 fact1598 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic24 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(T2Space (sp21)) :=
  propLogic10 _ _ _ fact1599 fact1600 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(T25Space (sp21)) :=
  propLogic1 _ _ fact1601 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic0 _ _ fact1602 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp21)))

private theorem fact1604 : ¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic32 _ _ fact1554 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(RegularSpace (sp21)) :=
  propLogic46 _ _ _ fact1595 fact1604 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1606 : ¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic107 _ _ fact1556 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic44 _ _ _ fact1595 fact1606 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1608 : NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)) :=
  propLogic80 _ _ _ fact1558 fact1560 («conditional_rule.uniform-cone-normal-countably-paracompact»
    (X := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : NormalSpace (sp21) :=
  propLogic45 _ _ _ fact1595 fact1608 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1610 : ¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic32 _ _ fact1562 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic44 _ _ _ fact1595 fact1610 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1612 : ¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic13 _ _ fact1564 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic46 _ _ _ fact1595 fact1612 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1614 : PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)) :=
  propLogic3 _ _ fact1598 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : PreconnectedSpace (sp21) :=
  propLogic43 _ _ _ fact1595 fact1614 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1616 : ¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic32 _ _ fact1571 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact1595 fact1616 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1618 : ¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic32 _ _ fact1573 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic46 _ _ _ fact1595 fact1618
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic47 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic24 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact1621 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic47 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic47 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic0 _ _ fact1624 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic1 _ _ fact1601 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic47 _ _ fact1595 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic0 _ _ fact1596 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp21)))

private theorem fact1629 : ¬(WeaklyLocallyCompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic107 _ _ fact1582 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem fact1630 : ¬(WeaklyLocallyCompactSpace (sp21)) :=
  propLogic46 _ _ _ fact1595 fact1629
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(DiscreteTopology (sp21)) :=
  propLogic0 _ _ fact1630 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic0 _ _ fact1605 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic0 _ _ fact1632 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp21)))

private theorem fact1634 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval)) :=
  propLogic105 _ _ fact1590 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic43 _ _ _ fact1595 fact1634
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1636 : ¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic32 _ _ fact1582 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(CompactSpace (sp21)) :=
  propLogic44 _ _ _ fact1595 fact1636 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1638 : ¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))) :=
  propLogic13 _ _ fact1593 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(ParacompactSpace (sp21)) :=
  propLogic46 _ _ _ fact1595 fact1638 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))

private theorem fact1640 : TopologyByExample.HasClosedPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) :=
  propLogic25 _ («conditional_rule.indiscrete-tail-blowup-has-closed-point» (X :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(T0Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact475 («conditional_rule.wedge-t0»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(T1Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact478 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(T2Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact458 («conditional_rule.wedge-t2»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(T25Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact459
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact460
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : ¬(R0Space TopologyByExample.SierpinskiCircle) :=
  propLogic8 _ _ _ Shared03.fact1109 Shared03.fact1110 (fun _ _ ↦
    «conditional_rule.r0-t0-implies-t1» (X := (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(RegularSpace TopologyByExample.SierpinskiCircle) :=
  propLogic1 _ _ fact1646 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(RegularSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 fact1640 fact1647 («conditional_rule.wedge-regular» (X
    := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(CompletelyRegularSpace TopologyByExample.SierpinskiCircle) :=
  propLogic0 _ _ fact1647 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1104 fact1640 fact1649
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : NormalSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 fact1640 fact770 Shared03.fact471
    («conditional_rule.wedge-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : CompletelyNormalSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1640 fact769 Shared03.fact432
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact466
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : PreconnectedSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact1100 Shared03.fact441
    («conditional_rule.wedge-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact1099 Shared03.fact457
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact401
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : LocallyConnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact1107 Shared03.fact422
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact425
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact462
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1660 : Nontrivial TopologyByExample.SierpinskiCircle := by
  have h3476 : Nontrivial TopologyByExample.SierpinskiCircle :=
    TopologyByExample.SierpinskiCircle.nontrivial
  exact h3476

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h3477 : Nontrivial TopologyByExample.SierpinskiCircle := condition1660
  propLogic110 _ _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact1100 Shared03.fact441
    Shared03.fact461 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact1661 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact477
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact479
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.SierpinskiCircle))
    (Y := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact480
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact481
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact452
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact476
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(DiscreteTopology (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact453
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact467
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact426
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : TopologyByExample.CountablyMetacompactSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact1103 Shared03.fact451
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(CompactSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact416
    («conditional_rule.wedge-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(ParacompactSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1640 Shared03.fact474
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

private theorem fact1675 : TopologyByExample.HasClosedPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) :=
  propLogic25 _ («conditional_rule.indiscrete-loop-blowup-has-closed-point» (X :=
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(T0Space (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact455 («conditional_rule.wedge-t0»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(T1Space (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact456 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(T2Space (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact457 («conditional_rule.wedge-t2»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(T25Space (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact458
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact459
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : ¬(RegularSpace (sp1)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 fact1675 fact1647 («conditional_rule.wedge-regular» (X
    := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1104 fact1675 fact1649
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : NormalSpace (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 fact1675 fact770 Shared02.fact470
    («conditional_rule.wedge-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : CompletelyNormalSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1675 fact769 Shared02.fact434
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact465
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : PreconnectedSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1675 Shared03.fact1100 Shared02.fact442
    («conditional_rule.wedge-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 fact1675 Shared03.fact1099 Shared02.fact476
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : TopologyByExample.ArcConnectedSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1675 Shared03.fact1097 Shared02.fact414
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : LocallyConnectedSpace (sp1) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 fact1675 Shared03.fact1107 Shared02.fact424
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact427
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact461
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h3540 : Nontrivial TopologyByExample.SierpinskiCircle := condition1660
  propLogic110 _ _ _ _ _ _ Shared03.fact1104 fact1675 Shared03.fact1100 Shared02.fact442
    Shared02.fact460 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact1692 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact478
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact479
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.SierpinskiCircle))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact480
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact481
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact453
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact477
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(DiscreteTopology (sp1)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact454
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact466
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact428
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 fact1675 Shared03.fact1103 Shared02.fact452
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(CompactSpace (sp1)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact418
    («conditional_rule.wedge-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(ParacompactSpace (sp1)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 fact1675 Shared02.fact473
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : T0Space (sp56) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared00.fact133 Shared01.fact1003
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : ¬(T1Space (sp56)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(T2Space (sp56)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(T25Space (sp56)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(RegularSpace (sp56)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : NormalSpace (sp56) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact469 Shared01.fact1021
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : CompletelyNormalSpace (sp56) :=
  propLogic185 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact430 Shared01.fact1015
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : PreconnectedSpace (sp56) :=
  propLogic185 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact439 Shared01.fact1020
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact438 Shared01.fact1019
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1011
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : LocallyConnectedSpace (sp56) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact420 Shared01.fact1024
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : LocallyPathConnectedSpace (sp56) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact419 Shared01.fact1023
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared01.fact1031
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic8 _ _ _ fact1717 fact1722 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic8 _ _ _ fact1719 fact1722 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(DiscreteTopology (sp56)) :=
  propLogic187 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic187 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic185 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact449 Shared01.fact1025
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(CompactSpace (sp56)) :=
  propLogic187 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(ParacompactSpace (sp56)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared01.fact1029 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (Prop)))

private theorem fact1736 : TopologyByExample.HasClosedPoint (sp32) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(T0Space (sp12)) :=
  propLogic47 _ _ fact1736 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(T1Space (sp12)) :=
  propLogic1 _ _ fact1737 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp12)))

private theorem fact1739 : WeaklyLocallyCompactSpace TopologyByExample.SierpinskiCircle :=
  propLogic4 _ _ Shared03.fact1098 (fun _ ↦
    «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.SierpinskiCircle)))

private theorem fact1740 : WeaklyLocallyCompactSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact1739 Shared02.fact920
    («conditional_rule.wedge-weakly-locally-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

private theorem fact1741 : WeaklyLocallyCompactSpace (sp12) :=
  propLogic81 _ _ _ fact1736 fact1740
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(RegularSpace (sp32)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact1647
    («conditional_rule.wedge-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(RegularSpace (sp12)) :=
  propLogic84 _ _ _ fact1736 fact1742 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(T2Space (sp12)) :=
  propLogic39 _ _ _ fact1741 fact1743 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(T25Space (sp12)) :=
  propLogic1 _ _ fact1744 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic0 _ _ fact1745 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact1649
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic120 _ _ _ fact1736 fact1747
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : NormalSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact770 Shared03.fact469
    («conditional_rule.wedge-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : NormalSpace (sp12) :=
  propLogic81 _ _ _ fact1736 fact1749 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : CompletelyNormalSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact769 Shared03.fact430
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : CompletelyNormalSpace (sp12) :=
  propLogic61 _ _ _ fact1736 fact1751 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic84 _ _ _ fact1736 fact1753 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : PreconnectedSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1100 Shared03.fact439
    («conditional_rule.wedge-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : PreconnectedSpace (sp12) :=
  propLogic61 _ _ _ fact1736 fact1755 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : TopologyByExample.PathPreconnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1099 Shared03.fact438
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : TopologyByExample.PathPreconnectedSpace (sp12) :=
  propLogic81 _ _ _ fact1736 fact1757 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : TopologyByExample.ArcConnectedSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1097 Shared03.fact1220
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : TopologyByExample.ArcConnectedSpace (sp12) :=
  propLogic61 _ _ _ fact1736 fact1759 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : LocallyConnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1107 Shared03.fact420
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : LocallyConnectedSpace (sp12) :=
  propLogic81 _ _ _ fact1736 fact1761 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : LocallyPathConnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1106 Shared03.fact419
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : LocallyPathConnectedSpace (sp12) :=
  propLogic81 _ _ _ fact1736 fact1763
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic47 _ _ fact1736 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic24 _ _ fact1736 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact1766 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic47 _ _ fact1736 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic47 _ _ fact1736 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic0 _ _ fact1769 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic1 _ _ fact1744 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic47 _ _ fact1736 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic0 _ _ fact1737 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(DiscreteTopology (sp12)) :=
  propLogic0 _ _ fact1772 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic0 _ _ fact1743 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic0 _ _ fact1775 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1103 Shared03.fact449
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic61 _ _ _ fact1736 fact1777
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(CompactSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(CompactSpace (sp12)) :=
  propLogic120 _ _ _ fact1736 fact1779 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(ParacompactSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(ParacompactSpace (sp12)) :=
  propLogic84 _ _ _ fact1736 fact1781 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : T0Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1109 Shared00.fact133
    («conditional_rule.wedge-t0» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(T1Space (sp32)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1110
    («conditional_rule.wedge-t1» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(T2Space TopologyByExample.SierpinskiCircle) :=
  propLogic1 _ _ Shared03.fact1110 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(T2Space (sp32)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact1785 («conditional_rule.wedge-t2»
    (X := (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(T25Space TopologyByExample.SierpinskiCircle) :=
  propLogic1 _ _ fact1785 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(T25Space (sp32)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact1787
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SierpinskiCircle) :=
  propLogic0 _ _ fact1787 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SierpinskiCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic111 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 fact1789
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic149 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1105
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

private theorem condition1792 : Nontrivial TopologyByExample.LongLine := by
  have h3741 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h3741

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  have _h3742 : Nontrivial TopologyByExample.LongLine := condition1792
  propLogic110 _ _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared03.fact1100 Shared03.fact439
    fact781 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.SierpinskiCircle)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact1793 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.SierpinskiCircle))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(DiscreteTopology (sp32)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared03.fact1104 Shared03.fact413 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.SierpinskiCircle)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : T0Space (sp59) :=
  propLogic137 _ _ _ Shared01.fact1119 fact799 («conditional_rule.sum-t0» (X := (unitInterval)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : T1Space (sp59) :=
  propLogic137 _ _ _ Shared01.fact1105 fact798 («conditional_rule.sum-t1» (X := (unitInterval)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : T2Space (sp59) :=
  propLogic137 _ _ _ Shared01.fact1104 fact797 («conditional_rule.sum-t2» (X := (unitInterval)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(T25Space (sp59)) :=
  propLogic93 _ _ _ fact803 («conditional_rule.sum-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic93 _ _ _ fact805 («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(RegularSpace (sp59)) :=
  propLogic93 _ _ _ fact913 («conditional_rule.sum-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(CompletelyRegularSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic38 _ _ _ fact799 fact805 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic93 _ _ _ fact1810 («conditional_rule.sum-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

private theorem fact1812 : R0Space TopologyByExample.SplitOriginHewittCorkscrew.Space :=
  propLogic3 _ _ fact798 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(NormalSpace TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic39 _ _ _ fact1812 fact1810 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(NormalSpace (sp59)) :=
  propLogic93 _ _ _ fact1813 («conditional_rule.sum-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(CompletelyNormalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact1813 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic93 _ _ _ fact1815 («conditional_rule.sum-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(PerfectlyNormalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic1 _ _ fact1815 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic93 _ _ _ fact1817 («conditional_rule.sum-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(PreconnectedSpace (sp59)) :=
  have _h3795 : Nonempty unitInterval := condition76
  have _h3796 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h3799 : Nonempty unitInterval := condition76
  have _h3800 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1820 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : LocallyConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact1109 fact818 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : LocallyPathConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact1110 fact817 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : TopologyByExample.LocallyArcConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact1081 fact821 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic0 _ _ fact1819 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(TotallySeparatedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact803 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

private theorem fact1827 : ¬(ExtremallyDisconnected
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic8 _ _ _ fact797 fact1826 (fun _ _ ↦
    «conditional_rule.extremally-disconnected-t2-implies-totally-separated» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(DiscreteTopology TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact1827 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic10 _ _ _ fact817 fact1828 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic93 _ _ _ fact1829 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic12 _ _ _ fact1805 fact1830 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h3825 : Nonempty unitInterval := condition76
  have _h3826 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TotallyDisconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic9 _ _ _ fact879 fact1828 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic93 _ _ _ fact1833 («conditional_rule.sum-totally-disconnected» (X := (unitInterval)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic93 _ _ _ fact1826 («conditional_rule.sum-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(ZeroDimensionalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic48 _ _ _ fact799 fact1826 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic93 _ _ _ fact1836 («conditional_rule.sum-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic27 _ _ _ fact821 fact1828 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic93 _ _ _ fact1838 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : ¬(DiscreteTopology (sp59)) :=
  propLogic93 _ _ _ fact1828 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

private theorem fact1841 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic1 _ _ fact805 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact1841 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic93 _ _ _ fact1842 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact1842 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic93 _ _ _ fact1844 («conditional_rule.sum-completely-metrizable» (X := (unitInterval)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space :=
    TopologyByExample.SplitOriginHewittCorkscrew.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : TopologyByExample.CountablyMetacompactSpace (sp59) :=
  propLogic137 _ _ _ Shared01.fact1098 fact1846 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

private theorem fact1848 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic27 _ _ _ fact797 fact913 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(CompactSpace TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic0 _ _ fact1848 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(CompactSpace (sp59)) :=
  propLogic93 _ _ _ fact1849 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(ParacompactSpace TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic39 _ _ _ fact797 fact1813 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(ParacompactSpace (sp59)) :=
  propLogic93 _ _ _ fact1851 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : T0Space (sp44) :=
  propLogic105 _ _ fact799 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : T1Space (sp44) :=
  propLogic105 _ _ fact798 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : T2Space (sp44) :=
  propLogic4 _ _ fact797 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(T25Space (sp44)) :=
  propLogic107 _ _ fact803 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic107 _ _ fact805 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(RegularSpace (sp44)) :=
  propLogic32 _ _ fact913 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic107 _ _ fact1810 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(NormalSpace (sp44)) :=
  propLogic32 _ _ fact1813 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic32 _ _ fact1815 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic13 _ _ fact1817 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : PreconnectedSpace (sp44) :=
  propLogic3 _ _ fact1863 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : LocallyConnectedSpace (sp44) :=
  propLogic4 _ _ fact818 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : LocallyPathConnectedSpace (sp44) :=
  propLogic18 _ _ fact817 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : TopologyByExample.LocallyArcConnectedSpace (sp44) :=
  propLogic18 _ _ fact821 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  have _h3899 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1869 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h3904 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic32 _ _ fact1842 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(DiscreteTopology (sp44)) :=
  propLogic0 _ _ fact1872 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic10 _ _ _ fact1867 fact1873 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic9 _ _ _ fact1864 fact1873 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic0 _ _ fact1856 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(ZeroDimensionalSpace (sp44)) :=
  have _h3917 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  have _h3920 : Nonempty TopologyByExample.SplitOriginHewittCorkscrew.Space := condition813
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic32 _ _ fact1844 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic105 _ _ fact1846 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(CompactSpace (sp44)) :=
  propLogic32 _ _ fact1849 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(ParacompactSpace (sp44)) :=
  propLogic13 _ _ fact1851 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(NormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared03.fact727 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(DiscreteTopology (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact262 fact1846
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(CompactSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(ParacompactSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact867 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h3963 : Nontrivial TopologyByExample.SplitOriginHewittCorkscrew.Space := condition888
  propLogic69 _ _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact203 fact879 Shared03.fact212
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact1899 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic70 _ _ _ _ _ Shared03.fact211 fact867 Shared03.fact204 fact1846
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic38 _ _ _ fact821 fact1828 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SplitOriginHewittCorkscrew.Space) :=
  propLogic1 _ _ fact1902 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : T0Space (sp64) :=
  propLogic64 _ _ fact1201 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : T1Space (sp64) :=
  propLogic64 _ _ fact1200 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : T2Space (sp64) :=
  propLogic3 _ _ fact1205 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : T25Space (sp64) :=
  propLogic64 _ _ fact1204 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic62 _ _ fact1208 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(RegularSpace (sp64)) :=
  propLogic62 _ _ fact1214 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(CompletelyRegularSpace (sp64)) :=
  propLogic28 _ _ fact1216 («conditional_rule.pathless-cone-completely-regular-reflection» (X :=
    (TopologyByExample.ScottArensSquare)))

private theorem fact1911 : LindelofSpace TopologyByExample.ScottArensSquare :=
  propLogic3 _ _ fact1210 (fun _ ↦ «conditional_rule.second-countable-implies-lindelof» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(ParacompactSpace TopologyByExample.ScottArensSquare) :=
  propLogic39 _ _ _ fact1205 fact1222 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.ScottArensSquare)))

private theorem fact1913 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic12 _ _ _ fact1911 fact1912 (fun _ _ ↦
    «conditional_rule.lindelof-countably-paracompact-implies-paracompact» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(NormalSpace (sp64)) :=
  propLogic32 _ _ fact1913 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(CompletelyNormalSpace TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1222 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic28 _ _ fact1915 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(PerfectlyNormalSpace TopologyByExample.ScottArensSquare) :=
  propLogic1 _ _ fact1915 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic28 _ _ fact1917 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : PreconnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : TopologyByExample.TotallyPathDisconnectedSpace (sp64) :=
  propLogic3 _ _ fact1236 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  have _h4010 : Nonempty TopologyByExample.ScottArensSquare := condition1226
  propLogic24 _ _ fact1205 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.ScottArensSquare)))

private theorem fact1922 : ¬(Subsingleton (sp64)) :=
  propLogic1 _ _ fact1921 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  propLogic2 _ _ _ fact1920 fact1922 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1923 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(DiscreteTopology TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(LocallyConnectedSpace TopologyByExample.ScottArensSquare) :=
  propLogic39 _ _ _ fact1199 fact1925 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(LocallyConnectedSpace (sp64)) :=
  propLogic28 _ _ fact1926 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic1 _ _ fact1927 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact1928 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact1921 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

private theorem fact1931 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.ScottArensSquare) :=
    TopologyByExample.ScottArensSquare.not_pseudocompactSpace

private theorem fact1932 : ¬(TopologyByExample.PseudocompactSpace (sp64)) :=
  propLogic28 _ _ fact1931 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  propLogic1 _ _ fact1932 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp64)))

private theorem fact1934 : ¬(CountablyCompactSpace TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1931 (fun _ ↦ «conditional_rule.countably-compact-implies-pseudocompact» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(CompactSpace TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1934 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.ScottArensSquare)))

private theorem fact1936 : ¬(WeaklyLocallyCompactSpace (sp64)) :=
  propLogic32 _ _ fact1935 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X
    := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(DiscreteTopology (sp64)) :=
  propLogic0 _ _ fact1936 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic9 _ _ _ fact1919 fact1937 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic1 _ _ fact1908 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic1 _ _ fact1910 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic8 _ _ _ fact1905 fact1938 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic0 _ _ fact1909 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic0 _ _ fact1942 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp64)))

private theorem fact1944 : TopologyByExample.MetacompactSpace TopologyByExample.ScottArensSquare :=
  propLogic6 _ _ _ fact1218 fact1200 (fun _ _ ↦ «conditional_rule.countable-t1-implies-metacompact»
    (X := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ScottArensSquare :=
  propLogic3 _ _ fact1944 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic33 _ _ fact1945 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : ¬(CompactSpace (sp64)) :=
  propLogic23 _ _ fact1935 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(ParacompactSpace (sp64)) :=
  propLogic23 _ _ fact1912 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic1 _ _ fact1931 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : ¬(PreconnectedSpace TopologyByExample.ScottArensSquare) :=
  propLogic8 _ _ _ fact1218 fact1949 (fun _ _ ↦
    «conditional_rule.connected-countable-implies-strongly-connected» (X :=
    (TopologyByExample.ScottArensSquare)))

private theorem fact1951 : ¬(TopologyByExample.HasIsolatedPoint
    TopologyByExample.ScottArensSquare) := TopologyByExample.ScottArensSquare.not_hasIsolatedPoint

private theorem fact1952 : ¬(Subsingleton TopologyByExample.ScottArensSquare) :=
  have _h4068 : Nonempty TopologyByExample.ScottArensSquare := condition1226
  propLogic1 _ _ fact1951 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-has-isolated-point» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic2 _ _ _ fact1236 fact1952 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic12 _ _ _ fact1218 fact1952 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : ¬(LocallyPathConnectedSpace TopologyByExample.ScottArensSquare) :=
  propLogic7 _ _ _ fact1236 fact1925 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.ScottArensSquare)))

private theorem fact1956 : Cardinal.mk TopologyByExample.ScottArensSquare < Cardinal.continuum :=
  propLogic3 _ _ fact1218 (fun _ ↦ «conditional_rule.countable-implies-cardinality-less-than-c» (X
    := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic48 _ _ _ fact1956 fact1925 (fun _ h2 ↦
    «conditional_rule.locally-arc-connected-less-than-continuum-implies-discrete» (X :=
    (TopologyByExample.ScottArensSquare)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1950 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScottArensSquare) :=
  propLogic1 _ _ fact1958 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.ScottArensSquare) :=
  propLogic87 _ _ _ fact1951 fact1952 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-point-implies-subsingleton» (X :=
    (TopologyByExample.ScottArensSquare)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ScottArensSquare) :=
  propLogic0 _ _ fact1213 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ScottArensSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : T0Space (sp35) :=
  propLogic178 _ _ fact1547 fact1547 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(T1Space (sp35)) :=
  propLogic179 _ _ fact1552 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(T2Space TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1552 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(T2Space (sp35)) :=
  propLogic179 _ _ fact1964 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(T25Space TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1964 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : ¬(T25Space (sp35)) :=
  propLogic179 _ _ fact1966 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1966 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic179 _ _ fact1968 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(RegularSpace (sp35)) :=
  propLogic179 _ _ fact1554 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic179 _ _ fact1556 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : NormalSpace (sp35) :=
  propLogic178 _ _ fact1558 fact1558 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic179 _ _ fact1562 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic179 _ _ fact1564 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(PreconnectedSpace (sp35)) :=
  have _h4114 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  have _h4115 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  have _h4118 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  have _h4119 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact1976 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic179 _ _ fact1571 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic179 _ _ fact1573 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1573 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic179 _ _ fact1980 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic0 _ _ fact1975 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact1982 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  have _h4136 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  have _h4137 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1552 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic179 _ _ fact1985 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic179 _ _ fact1551 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(TotallySeparatedSpace TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1551 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic179 _ _ fact1988 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic179 _ _ fact1584 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : TopologyByExample.ScatteredSpace (sp35) :=
  propLogic178 _ _ fact1546 fact1546 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(DiscreteTopology TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1571 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(DiscreteTopology (sp35)) :=
  propLogic179 _ _ fact1992 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1564 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic179 _ _ fact1994 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1994 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic179 _ _ fact1996 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic178 _ _ fact1590 fact1590 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(CompactSpace (sp35)) :=
  propLogic179 _ _ fact1582 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2000 : ¬(ParacompactSpace (sp35)) :=
  propLogic179 _ _ fact1593 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : T0Space (sp42) :=
  propLogic5 _ _ _ Shared03.fact901 fact1547 (fun _ _ ↦ «conditional_rule.product-t0.forward» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem condition2002 : Nonempty TopologyByExample.KhalimskyOmegaOne := by
  have h4174 : Nonempty TopologyByExample.KhalimskyOmegaOne := inferInstance
  exact h4174

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(T1Space (sp42)) :=
  have _h4175 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4176 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact532 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(T2Space (sp42)) :=
  have _h4179 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4180 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact524 («conditional_rule.product-t2» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(T25Space (sp42)) :=
  have _h4183 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4184 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact534 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  have _h4187 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4188 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact522 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(RegularSpace (sp42)) :=
  have _h4191 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4192 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact528 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(CompletelyRegularSpace (sp42)) :=
  have _h4195 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4196 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact515 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(NormalSpace (sp42)) :=
  have _h4199 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic28 _ _ Shared03.fact877 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(CompletelyNormalSpace (sp42)) :=
  have _h4202 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic28 _ _ Shared03.fact878 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : ¬(PerfectlyNormalSpace (sp42)) :=
  have _h4205 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic28 _ _ Shared00.fact527 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : PreconnectedSpace (sp42) :=
  propLogic5 _ _ _ Shared03.fact886 fact1548 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h4210 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4211 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared03.fact887 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact2013 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(LocallyConnectedSpace (sp42)) :=
  have _h4216 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4217 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic97 _ _ _ fact1571 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : ¬(LocallyPathConnectedSpace (sp42)) :=
  have _h4220 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4221 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared03.fact888 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact2016 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic167 _ _ _ Shared00.fact521 fact1550
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact2018 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h4230 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4231 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic97 _ _ _ fact1567 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  have _h4234 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4235 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact530 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(TotallyDisconnectedSpace (sp42)) :=
  have _h4238 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4239 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact531 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TotallySeparatedSpace (sp42)) :=
  have _h4242 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4243 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact533 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(ZeroDimensionalSpace (sp42)) :=
  have _h4246 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4247 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact519 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : TopologyByExample.ScatteredSpace (sp42) :=
  propLogic5 _ _ _ Shared03.fact869 fact1546 (fun _ _ ↦
    «conditional_rule.product-scattered.forward» (X := (TopologyByExample.KhalimskyOmegaOne)) (Y :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(DiscreteTopology (sp42)) :=
  have _h4252 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic28 _ _ Shared00.fact520 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  have _h4255 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4256 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact525 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  have _h4259 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4260 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic100 _ _ _ Shared00.fact509 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic99 _ _ _ _ _ Shared00.fact504 fact1590
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(CompactSpace (sp42)) :=
  have _h4265 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  have _h4266 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic97 _ _ _ fact1582 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(ParacompactSpace (sp42)) :=
  have _h4269 : Nonempty TopologyByExample.KhalimskyOmegaOne := condition2002
  propLogic28 _ _ fact1593 («conditional_rule.product-paracompact-second-factor» (X :=
    (TopologyByExample.KhalimskyOmegaOne)) (Y := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic0 _ _ fact1568 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1549 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : T0Space (sp46) :=
  propLogic26 _ _ fact1547 («conditional_rule.closed-extension-t0» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : ¬(T1Space (sp46)) :=
  have _h4278 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(T2Space (sp46)) :=
  have _h4281 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(T25Space (sp46)) :=
  propLogic1 _ _ fact2036 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic0 _ _ fact2037 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(RegularSpace (sp46)) :=
  have _h4288 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic0 _ _ fact2039 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp46)))

private theorem fact2041 : PreirreducibleSpace (sp46) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : TopologyByExample.StronglyConnectedSpace (sp46) :=
  propLogic4 _ _ fact2041 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp46)))

private theorem fact2043 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1567 (fun _ ↦ «conditional_rule.ultraconnected-implies-strongly-connected» (X
    := (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem fact2044 : ¬(TopologyByExample.UltraconnectedSpace (sp46)) :=
  propLogic23 _ _ fact2043 («conditional_rule.closed-extension-ultraconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(NormalSpace (sp46)) :=
  propLogic8 _ _ _ fact2042 fact2044 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp46)))

private theorem fact2046 : ¬(TopologyByExample.HereditarilyConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) :=
  propLogic1 _ _ fact1562 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem fact2047 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp46)) :=
  propLogic23 _ _ fact2046 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic2 _ _ _ fact2041 fact2047 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(PerfectlyNormalSpace (sp46)) :=
  have _h4309 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : TopologyByExample.PathPreconnectedSpace (sp46) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : PreconnectedSpace (sp46) :=
  propLogic3 _ _ fact2050 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  have _h4316 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : LocallyPathConnectedSpace (sp46) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : LocallyConnectedSpace (sp46) :=
  propLogic3 _ _ fact2053 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  have _h4323 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic223 _ _ _ fact1548 fact1549 («conditional_rule.closed-extension-biconnected-reflection»
    (X := (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic62 _ _ fact1551 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp46)) :=
  propLogic1 _ _ fact2035 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(TotallyDisconnectedSpace (sp46)) :=
  have _h4332 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TotallySeparatedSpace (sp46)) :=
  have _h4335 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(ZeroDimensionalSpace (sp46)) :=
  have _h4338 : Nonempty TopologyByExample.ScatteredOmegaOneInterval := condition1540
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : TopologyByExample.ScatteredSpace (sp46) :=
  propLogic26 _ _ fact1546 («conditional_rule.closed-extension-scattered» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(DiscreteTopology (sp46)) :=
  propLogic0 _ _ fact2061 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic0 _ _ fact2036 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic0 _ _ fact2064 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp46)))

private theorem fact2066 : CountablyCompactSpace (sp46) :=
  propLogic26 _ _ fact1559 («conditional_rule.closed-extension-countably-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

private theorem fact2067 : TopologyByExample.CountablyParacompactSpace (sp46) :=
  propLogic4 _ _ fact2066 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic3 _ _ fact2067 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(CompactSpace (sp46)) :=
  propLogic23 _ _ fact1582 («conditional_rule.closed-extension-compact» (X :=
    (TopologyByExample.ScatteredOmegaOneInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(ParacompactSpace (sp46)) :=
  propLogic10 _ _ _ fact2066 fact2069 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : T0Space (sp38) :=
  propLogic137 _ _ _ fact1415 Shared02.fact724 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : T1Space (sp38) :=
  propLogic137 _ _ _ fact1418 Shared02.fact733 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : T2Space (sp38) :=
  propLogic137 _ _ _ fact1417 Shared02.fact734 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : T25Space (sp38) :=
  propLogic137 _ _ _ fact1425 Shared02.fact739 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : TopologyByExample.FunctionallyHausdorffSpace (sp38) :=
  propLogic137 _ _ _ fact1424 Shared02.fact725 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : RegularSpace (sp38) :=
  propLogic137 _ _ _ fact1428 Shared02.fact730 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : CompletelyRegularSpace (sp38) :=
  propLogic137 _ _ _ fact1423 Shared02.fact716 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : NormalSpace (sp38) :=
  propLogic137 _ _ _ fact1421 Shared02.fact729 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact715 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact712 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : TotallyDisconnectedSpace (sp38) :=
  propLogic137 _ _ _ fact1440 Shared02.fact735 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(DiscreteTopology (sp38)) :=
  propLogic93 _ _ _ Shared02.fact721 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(PreconnectedSpace (sp38)) :=
  propLogic38 _ _ _ fact2081 fact2082 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : TopologyByExample.ScatteredSpace (sp38) :=
  propLogic137 _ _ _ fact1414 Shared02.fact731 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  propLogic254 _ _ _ Shared02.fact732 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  propLogic8 _ _ _ fact2084 fact2085 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact2086 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact728 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact726 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact727 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic8 _ _ _ fact2084 fact2085 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact2091 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : TopologyByExample.TotallyPathDisconnectedSpace (sp38) :=
  propLogic137 _ _ _ fact1453 Shared02.fact736 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic68 _ _ _ fact1441 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic68 _ _ _ fact1457 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact713 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic93 _ _ _ Shared02.fact714 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

private theorem fact2098 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.StationaryGraph.SpaceNotTS := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic137 _ _ _ fact2098 Shared02.fact720 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(CompactSpace (sp38)) :=
  propLogic68 _ _ _ fact1467 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(ParacompactSpace (sp38)) :=
  propLogic68 _ _ _ fact1469 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceNotTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

private theorem fact2102 : TopologyByExample.ScatteredSpace TopologyByExample.SolomonVariant.Space
    := TopologyByExample.SolomonVariant.scatteredSpace

private theorem fact2103 : T0Space TopologyByExample.SolomonVariant.Space :=
  propLogic4 _ _ fact2102 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : T0Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact637 fact2103 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2105 : T2Space TopologyByExample.SolomonVariant.Space :=
    TopologyByExample.SolomonVariant.t2Space

private theorem fact2106 : T1Space TopologyByExample.SolomonVariant.Space :=
  propLogic3 _ _ fact2105 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : T1Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact645 fact2106 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : T2Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact630 fact2105 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2109 : TotallySeparatedSpace TopologyByExample.SolomonVariant.Space :=
    TopologyByExample.SolomonVariant.totallySeparatedSpace

private theorem fact2110 : T25Space TopologyByExample.SolomonVariant.Space :=
  propLogic4 _ _ fact2109 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : T25Space (sp53) :=
  propLogic138 _ _ _ Shared02.fact649 fact2110 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2112 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SolomonVariant.Space :=
  propLogic3 _ _ fact2109 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : TopologyByExample.FunctionallyHausdorffSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact638 fact2112 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2114 : CompletelyRegularSpace TopologyByExample.SolomonVariant.Space :=
    TopologyByExample.SolomonVariant.completelyRegularSpace

private theorem fact2115 : RegularSpace TopologyByExample.SolomonVariant.Space :=
  propLogic4 _ _ fact2114 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : RegularSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact644 fact2115 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : CompletelyRegularSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact625 fact2114 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(NormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem condition2121 : Nonempty TopologyByExample.MADPsiSpace := by
  have h4449 : Nonempty TopologyByExample.MADPsiSpace := inferInstance
  exact h4449

private theorem condition2122 : Nonempty TopologyByExample.SolomonVariant.Space := by
  have h4451 : Nonempty TopologyByExample.SolomonVariant.Space := inferInstance
  exact h4451

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(PreconnectedSpace (sp53)) :=
  have _h4450 : Nonempty TopologyByExample.MADPsiSpace := condition2121
  have _h4452 : Nonempty TopologyByExample.SolomonVariant.Space := condition2122
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.MADPsiSpace)) (Y :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h4455 : Nonempty TopologyByExample.MADPsiSpace := condition2121
  have _h4456 : Nonempty TopologyByExample.SolomonVariant.Space := condition2122
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.MADPsiSpace))
    (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact2124 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact640 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact641 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact639 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact2123 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact2129 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h4471 : Nonempty TopologyByExample.MADPsiSpace := condition2121
  have _h4472 : Nonempty TopologyByExample.SolomonVariant.Space := condition2122
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2132 : TotallyDisconnectedSpace TopologyByExample.SolomonVariant.Space :=
  propLogic3 _ _ fact2109 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.SolomonVariant.Space)))

private theorem fact2133 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SolomonVariant.Space :=
  propLogic4 _ _ fact2132 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : TopologyByExample.TotallyPathDisconnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact647 fact2133 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : TotallyDisconnectedSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact646 fact2132 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : TotallySeparatedSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact648 fact2109 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2137 : ¬(ZeroDimensionalSpace TopologyByExample.SolomonVariant.Space) :=
    TopologyByExample.SolomonVariant.not_zeroDimensionalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic97 _ _ _ fact2137 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : TopologyByExample.ScatteredSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact636 fact2102 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(DiscreteTopology (sp53)) :=
  propLogic100 _ _ _ Shared02.fact629 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact619 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact620 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

private theorem fact2143 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SolomonVariant.Space :=
    TopologyByExample.SolomonVariant.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic138 _ _ _ Shared02.fact621 fact2143 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(CompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact616 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(ParacompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared02.fact642 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.MADPsiSpace)) (Y := (TopologyByExample.SolomonVariant.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(T0Space (sp36)) :=
  propLogic97 _ _ _ Shared02.fact367 («conditional_rule.sum-t0» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(T1Space (sp36)) :=
  propLogic97 _ _ _ Shared02.fact368 («conditional_rule.sum-t1» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(T2Space (sp36)) :=
  propLogic97 _ _ _ Shared02.fact369 («conditional_rule.sum-t2» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(T25Space (sp36)) :=
  propLogic97 _ _ _ Shared02.fact370 («conditional_rule.sum-urysohn» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact371 («conditional_rule.sum-functionally-hausdorff» (X := (Prop))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(RegularSpace (sp36)) :=
  propLogic100 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic100 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : NormalSpace (sp36) :=
  propLogic138 _ _ _ Shared01.fact1021 Shared02.fact374 («conditional_rule.sum-normal» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : CompletelyNormalSpace (sp36) :=
  propLogic138 _ _ _ Shared01.fact1015 Shared02.fact363 («conditional_rule.sum-completely-normal»
    (X := (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic100 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition2157 : Nonempty Prop := by
  have h4521 : Nonempty Prop := inferInstance
  exact h4521

private theorem condition2158 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)) := by
  have h4523 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)) := inferInstance
  exact h4523

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(PreconnectedSpace (sp36)) :=
  have _h4522 : Nonempty Prop := condition2157
  have _h4524 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)) := condition2158
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  have _h4527 : Nonempty Prop := condition2157
  have _h4528 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)) := condition2158
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic0 _ _ fact2160 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : LocallyConnectedSpace (sp36) :=
  propLogic138 _ _ _ Shared01.fact1024 Shared02.fact360 («conditional_rule.sum-locally-connected»
    (X := (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact361 («conditional_rule.sum-locally-path-connected» (X := (Prop))
    (Y := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact372 («conditional_rule.sum-locally-arc-connected» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic0 _ _ fact2159 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic8 _ _ _ fact2162 fact2160 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  have _h4543 : Nonempty Prop := condition2157
  have _h4544 : Nonempty (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)) := condition2158
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact377 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact378 («conditional_rule.sum-totally-disconnected» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact379 («conditional_rule.sum-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact380 («conditional_rule.sum-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact376 («conditional_rule.sum-scattered» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(DiscreteTopology (sp36)) :=
  propLogic97 _ _ _ Shared02.fact366 («conditional_rule.sum-discrete» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact373 («conditional_rule.sum-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact362 («conditional_rule.sum-completely-metrizable» (X := (Prop)) (Y
    := (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic138 _ _ _ Shared01.fact1025 Shared02.fact364
    («conditional_rule.sum-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(CompactSpace (sp36)) :=
  propLogic97 _ _ _ Shared02.fact359 («conditional_rule.sum-compact» (X := (Prop)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ParacompactSpace (sp36) :=
  propLogic138 _ _ _ Shared01.fact1032 Shared02.fact375 («conditional_rule.sum-paracompact» (X :=
    (Prop)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : T0Space (sp71) :=
  propLogic137 _ _ _ Shared02.fact122 Shared01.fact1003 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(T1Space (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(T2Space (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(T25Space (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(RegularSpace (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(CompletelyRegularSpace (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : NormalSpace (sp71) :=
  propLogic137 _ _ _ Shared02.fact109 Shared01.fact1021 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : CompletelyNormalSpace (sp71) :=
  propLogic137 _ _ _ Shared02.fact106 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(PerfectlyNormalSpace (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

private theorem condition2189 : Nonempty TopologyByExample.BernsteinPlane.carrier := by
  have h4589 : Nonempty TopologyByExample.BernsteinPlane.carrier := inferInstance
  exact h4589

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(PreconnectedSpace (sp71)) :=
  have _h4590 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2189
  have _h4591 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(TopologyByExample.PathPreconnectedSpace (sp71)) :=
  have _h4594 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2189
  have _h4595 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : ¬(TopologyByExample.ArcConnectedSpace (sp71)) :=
  propLogic0 _ _ fact2191 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : LocallyConnectedSpace (sp71) :=
  propLogic137 _ _ _ Shared02.fact123 Shared01.fact1024 («conditional_rule.sum-locally-connected»
    (X := (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(LocallyPathConnectedSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact127 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact128 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(TopologyByExample.BiconnectedSpace (sp71)) :=
  propLogic0 _ _ fact2190 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TopologyByExample.HasDispersionPoint (sp71)) :=
  propLogic8 _ _ _ fact2193 fact2191 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp71)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(TopologyByExample.StronglyConnectedSpace (sp71)) :=
  have _h4610 : Nonempty TopologyByExample.BernsteinPlane.carrier := condition2189
  have _h4611 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1036 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TotallyDisconnectedSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact131 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TotallySeparatedSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact132 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(ZeroDimensionalSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact135 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TopologyByExample.ScatteredSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact117 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(DiscreteTopology (sp71)) :=
  propLogic68 _ _ _ Shared02.fact118 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(TopologicalSpace.MetrizableSpace (sp71)) :=
  propLogic93 _ _ _ Shared01.fact1013 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : TopologyByExample.CountablyMetacompactSpace (sp71) :=
  propLogic137 _ _ _ Shared02.fact115 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.BernsteinPlane.carrier))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : ¬(CompactSpace (sp71)) :=
  propLogic68 _ _ _ Shared02.fact102 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ParacompactSpace (sp71) :=
  propLogic137 _ _ _ Shared02.fact107 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.BernsteinPlane.carrier)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(T0Space (sp76)) :=
  propLogic68 _ _ _ Shared03.fact836 («conditional_rule.sum-t0» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(T1Space (sp76)) :=
  propLogic68 _ _ _ Shared01.fact229 («conditional_rule.sum-t1» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : ¬(T2Space (sp76)) :=
  propLogic68 _ _ _ Shared01.fact230 («conditional_rule.sum-t2» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : ¬(T25Space (sp76)) :=
  propLogic68 _ _ _ Shared01.fact235 («conditional_rule.sum-urysohn» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact196 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(RegularSpace (sp76)) :=
  propLogic93 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(CompletelyRegularSpace (sp76)) :=
  propLogic93 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : NormalSpace (sp76) :=
  propLogic137 _ _ _ Shared01.fact220 Shared01.fact1021 («conditional_rule.sum-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : CompletelyNormalSpace (sp76) :=
  propLogic137 _ _ _ Shared01.fact179 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(PerfectlyNormalSpace (sp76)) :=
  propLogic93 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

private theorem condition2220 : Nonempty ℝ := by
  have h4657 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h4657

private theorem condition2221 : Nonempty (ℝ × WithTopology Bool ⊤) := by
  have h4658 : Nonempty ℝ := condition2220
  let : Nonempty ℝ := h4658
  have h4659 : Nonempty (WithTopology Bool ⊤) := condition140
  let : Nonempty (WithTopology Bool ⊤) := h4659
  have h4656 : Nonempty (ℝ × WithTopology Bool ⊤) := inferInstance
  exact h4656

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(PreconnectedSpace (sp76)) :=
  have _h4660 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2221
  have _h4661 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologyByExample.PathPreconnectedSpace (sp76)) :=
  have _h4664 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2221
  have _h4665 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(TopologyByExample.ArcConnectedSpace (sp76)) :=
  propLogic0 _ _ fact2223 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : LocallyConnectedSpace (sp76) :=
  propLogic137 _ _ _ Shared01.fact209 Shared01.fact1024 («conditional_rule.sum-locally-connected»
    (X := (ℝ × WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : LocallyPathConnectedSpace (sp76) :=
  propLogic137 _ _ _ Shared01.fact210 Shared01.fact1023
    («conditional_rule.sum-locally-path-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp76)) :=
  propLogic93 _ _ _ Shared01.fact1031 («conditional_rule.sum-locally-arc-connected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic0 _ _ fact2222 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp76)))

private theorem fact2229 : ¬(TopologyByExample.HasCountableDispersionSet (sp76)) :=
  propLogic68 _ _ _ Shared01.fact204 («conditional_rule.sum-has-countable-dispersion-set» (X := (ℝ
    × WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic1 _ _ fact2229 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  have _h4682 : Nonempty (ℝ × WithTopology Bool ⊤) := condition2221
  have _h4683 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ × WithTopology Bool ⊤)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  propLogic68 _ _ _ Shared03.fact815 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact231 («conditional_rule.sum-totally-disconnected» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact233 («conditional_rule.sum-totally-separated» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(ZeroDimensionalSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact238 («conditional_rule.sum-zero-dimensional» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact225 («conditional_rule.sum-scattered» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(DiscreteTopology (sp76)) :=
  propLogic68 _ _ _ Shared01.fact192 («conditional_rule.sum-discrete» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact215 («conditional_rule.sum-metrizable» (X := (ℝ × WithTopology
    Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact176 («conditional_rule.sum-completely-metrizable» (X := (ℝ ×
    WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic137 _ _ _ Shared01.fact190 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (ℝ × WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(CompactSpace (sp76)) :=
  propLogic68 _ _ _ Shared01.fact172 («conditional_rule.sum-compact» (X := (ℝ × WithTopology Bool
    ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ParacompactSpace (sp76) :=
  propLogic137 _ _ _ Shared01.fact222 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (ℝ × WithTopology Bool ⊤)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : T0Space ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact81 Shared01.fact1003 («conditional_rule.sum-t0» (X := (ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(T1Space ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1004 («conditional_rule.sum-t1» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(T2Space ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1005 («conditional_rule.sum-t2» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(T25Space ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1027 («conditional_rule.sum-urysohn» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1028 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(RegularSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1017 («conditional_rule.sum-regular» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(CompletelyRegularSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1018 («conditional_rule.sum-completely-regular» (X := (ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : NormalSpace ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact216 Shared01.fact1021 («conditional_rule.sum-normal» (X := (ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : CompletelyNormalSpace ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact178 Shared01.fact1015 («conditional_rule.sum-completely-normal»
    (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(PerfectlyNormalSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1033 («conditional_rule.sum-perfectly-normal» (X := (ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(PreconnectedSpace ((ℝ) ⊕ (Prop))) :=
  have _h4728 : Nonempty ℝ := condition2220
  have _h4729 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(TopologyByExample.PathPreconnectedSpace ((ℝ) ⊕ (Prop))) :=
  have _h4732 : Nonempty ℝ := condition2220
  have _h4733 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(TopologyByExample.ArcConnectedSpace ((ℝ) ⊕ (Prop))) :=
  propLogic0 _ _ fact2254 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((ℝ) ⊕ (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : LocallyConnectedSpace ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact207 Shared01.fact1024 («conditional_rule.sum-locally-connected»
    (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : LocallyPathConnectedSpace ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact206 Shared01.fact1023
    («conditional_rule.sum-locally-path-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1031 («conditional_rule.sum-locally-arc-connected» (X := (ℝ)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(TopologyByExample.BiconnectedSpace ((ℝ) ⊕ (Prop))) :=
  propLogic0 _ _ fact2253 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := ((ℝ) ⊕
    (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.HasDispersionPoint ((ℝ) ⊕ (Prop))) :=
  propLogic8 _ _ _ fact2256 fact2254 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := ((ℝ) ⊕
    (Prop))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(TopologyByExample.StronglyConnectedSpace ((ℝ) ⊕ (Prop))) :=
  have _h4748 : Nonempty ℝ := condition2220
  have _h4749 : Nonempty Prop := condition2157
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact962 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ))
    (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TotallyDisconnectedSpace ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact961 («conditional_rule.sum-totally-disconnected» (X := (ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TotallySeparatedSpace ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared00.fact963 («conditional_rule.sum-totally-separated» (X := (ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(ZeroDimensionalSpace ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared01.fact237 («conditional_rule.sum-zero-dimensional» (X := (ℝ)) (Y :=
    (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologyByExample.ScatteredSpace ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared01.fact79 («conditional_rule.sum-scattered» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(DiscreteTopology ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared01.fact191 («conditional_rule.sum-discrete» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(TopologicalSpace.MetrizableSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1013 («conditional_rule.sum-metrizable» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ) ⊕ (Prop))) :=
  propLogic93 _ _ _ Shared01.fact1014 («conditional_rule.sum-completely-metrizable» (X := (ℝ)) (Y
    := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : TopologyByExample.CountablyMetacompactSpace ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact188 Shared01.fact1025
    («conditional_rule.sum-countably-metacompact» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : ¬(CompactSpace ((ℝ) ⊕ (Prop))) :=
  propLogic68 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : ParacompactSpace ((ℝ) ⊕ (Prop)) :=
  propLogic137 _ _ _ Shared01.fact221 Shared01.fact1032 («conditional_rule.sum-paracompact» (X :=
    (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : T0Space (sp74) :=
  propLogic184 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact81 Shared01.fact1003
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(T1Space (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1004
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(T2Space (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1005
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(T25Space (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1028
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(RegularSpace (sp74)) :=
  propLogic191 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1017
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (Prop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(CompletelyRegularSpace (sp74)) :=
  propLogic192 _ _ _ _ _ Shared01.fact68 Shared01.fact1029 Shared01.fact1018
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (Prop)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14
