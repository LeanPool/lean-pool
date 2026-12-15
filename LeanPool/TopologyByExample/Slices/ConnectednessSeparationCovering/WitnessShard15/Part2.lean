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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard15.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1161 : ¬(T2Space (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact267 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(T25Space (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact283
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact284
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(RegularSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact292
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact279
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(NormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact275 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact276
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact290
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : TopologyByExample.PathPreconnectedSpace TopologyByExample.Telophase :=
    TopologyByExample.Telophase.pathPreconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : PreconnectedSpace TopologyByExample.Telophase :=
  propLogic3 _ _ fact1169 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : PreconnectedSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact280 fact1170
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact289 fact1169
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Telophase) :=
    TopologyByExample.Telophase.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic71 _ _ _ _ _ Shared03.fact273 fact1157 fact1173 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Telophase
    := TopologyByExample.Telophase.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : LocallyPathConnectedSpace TopologyByExample.Telophase :=
  propLogic4 _ _ fact1175 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1177 : LocallyConnectedSpace TopologyByExample.Telophase :=
  propLogic3 _ _ fact1176 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : LocallyConnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact288 fact1177
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : LocallyPathConnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact285 fact1176
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Telophase)
    := TopologyByExample.Telophase.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.Telophase) :=
  propLogic8 _ _ _ fact1169 fact1181 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.Telophase) :=
  propLogic1 _ _ fact1182 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.Telophase)))

private theorem condition1184 : Nontrivial TopologyByExample.HewittStarDoubledCircle := by
  have h2273 : Nontrivial TopologyByExample.HewittStarDoubledCircle := inferInstance
  exact h2273

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h2274 : Nontrivial TopologyByExample.HewittStarDoubledCircle := condition1184
  propLogic69 _ _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact280 fact1170 fact1183
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact1185 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic74 _ _ _ _ _ Shared03.fact273 fact1157 fact1181
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact286
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact293
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact295
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact296
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact294
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(DiscreteTopology (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact282
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact268
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact269
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : CompactSpace TopologyByExample.Telophase :=
    TopologyByExample.Telophase.compactSpace

private theorem fact1197 : CountablyCompactSpace TopologyByExample.Telophase :=
  propLogic4 _ _ fact1196 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.Telophase)))

private theorem fact1198 : TopologyByExample.CountablyParacompactSpace TopologyByExample.Telophase
    :=
  propLogic4 _ _ fact1197 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : TopologyByExample.CountablyMetacompactSpace TopologyByExample.Telophase
    :=
  propLogic3 _ _ fact1198 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic70 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact281 fact1199
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y := (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(CompactSpace (sp19)) :=
  propLogic114 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact266
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(ParacompactSpace (sp19)) :=
  propLogic73 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact265
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

private theorem fact1203 : TopologyByExample.HasClosedPoint (sp64) :=
  propLogic49 _ _ _ Shared01.fact1107 Shared03.fact413 (fun _ _ ↦
    «conditional_rule.product-has-closed-point» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(T0Space (sp36)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(T1Space (sp36)) :=
  propLogic1 _ _ fact1204 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : TopologyByExample.PathPreconnectedSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1113 Shared03.fact438 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic81 _ _ _ fact1203 fact1206 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic24 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(T2Space (sp36)) :=
  propLogic10 _ _ _ fact1207 fact1208 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : ¬(T25Space (sp36)) :=
  propLogic1 _ _ fact1209 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic0 _ _ fact1210 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : RegularSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1091 Shared02.fact921 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : RegularSpace (sp36) :=
  propLogic81 _ _ _ fact1203 fact1212 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : CompletelyRegularSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1092 Shared02.fact922 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : CompletelyRegularSpace (sp36) :=
  propLogic61 _ _ _ fact1203 fact1214 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : NormalSpace (sp64) :=
  propLogic96 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact1085 Shared01.fact1091 Shared01.fact1116
    Shared03.fact469 Shared03.fact448
    («conditional_rule.product-normal-compact-regular-second-countable» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : NormalSpace (sp36) :=
  propLogic81 _ _ _ fact1203 fact1216 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared02.fact905 Shared01.fact1105 Shared01.fact1101
    Shared01.fact1083 («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic120 _ _ _ fact1203 fact1218 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1220 : Nonempty unitInterval := by
  have h2344 : Nonempty unitInterval := inferInstance
  exact h2344

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : ¬(PerfectlyNormalSpace (sp64)) :=
  have _h2345 : Nonempty unitInterval := condition1220
  propLogic28 _ _ Shared02.fact905 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic84 _ _ _ fact1203 fact1221 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : PreconnectedSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1094 Shared03.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : PreconnectedSpace (sp36) :=
  propLogic61 _ _ _ fact1203 fact1223 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : LocallyConnectedSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1109 Shared03.fact420 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1226 : LocallyConnectedSpace (sp36) :=
  propLogic81 _ _ _ fact1203 fact1225 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : LocallyPathConnectedSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1110 Shared03.fact419 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : LocallyPathConnectedSpace (sp36) :=
  propLogic81 _ _ _ fact1203 fact1227
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic24 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact1230 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic0 _ _ fact1233 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic1 _ _ fact1209 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1236 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic0 _ _ fact1204 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(DiscreteTopology (sp36)) :=
  propLogic0 _ _ fact1236 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic0 _ _ fact1222 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic0 _ _ fact1239 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic95 _ _ _ _ _ Shared01.fact1085 Shared03.fact449
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic61 _ _ _ fact1203 fact1241
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp64)))

private theorem condition1243 : Nonempty TopologyByExample.LongLine := by
  have h2391 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h2391

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(CompactSpace (sp64)) :=
  have _h2390 : Nonempty unitInterval := condition1220
  have _h2392 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared03.fact414 («conditional_rule.product-compact» (X := (unitInterval)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(CompactSpace (sp36)) :=
  propLogic120 _ _ _ fact1203 fact1244 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(ParacompactSpace (sp64)) :=
  have _h2397 : Nonempty unitInterval := condition1220
  propLogic28 _ _ Shared03.fact472 («conditional_rule.product-paracompact-second-factor» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(ParacompactSpace (sp36)) :=
  propLogic84 _ _ _ fact1203 fact1246 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(T0Space (sp35)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(T1Space (sp35)) :=
  propLogic1 _ _ fact1248 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : LocallyPathConnectedSpace (sp35) :=
  propLogic81 _ _ _ fact1203 fact1227
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(T2Space (sp35)) :=
  propLogic10 _ _ _ fact1250 fact1251 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(T25Space (sp35)) :=
  propLogic1 _ _ fact1252 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic0 _ _ fact1253 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : RegularSpace (sp35) :=
  propLogic81 _ _ _ fact1203 fact1212 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : CompletelyRegularSpace (sp35) :=
  propLogic61 _ _ _ fact1203 fact1214 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : NormalSpace (sp35) :=
  propLogic81 _ _ _ fact1203 fact1216 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1258 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic120 _ _ _ fact1203 fact1218 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1259 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic84 _ _ _ fact1203 fact1221 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : PreconnectedSpace (sp35) :=
  propLogic61 _ _ _ fact1203 fact1223 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : TopologyByExample.PathPreconnectedSpace (sp35) :=
  propLogic81 _ _ _ fact1203 fact1206 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : TopologyByExample.ArcConnectedSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1080 Shared03.fact1220 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : TopologyByExample.ArcConnectedSpace (sp35) :=
  propLogic61 _ _ _ fact1203 fact1262 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : LocallyConnectedSpace (sp35) :=
  propLogic81 _ _ _ fact1203 fact1225 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic24 _ _ fact1203 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact1265 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic0 _ _ fact1268 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic1 _ _ fact1252 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic47 _ _ fact1203 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic0 _ _ fact1248 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(DiscreteTopology (sp35)) :=
  propLogic0 _ _ fact1271 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1274 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1259 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1274 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : TopologyByExample.CountablyMetacompactSpace (sp35) :=
  propLogic61 _ _ _ fact1203 fact1241
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(CompactSpace (sp35)) :=
  propLogic120 _ _ _ fact1203 fact1244 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(ParacompactSpace (sp35)) :=
  propLogic84 _ _ _ fact1203 fact1246 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp64)))

private theorem condition1279 : Nonempty (WithTopology Bool ⊤) := by
  have h2466 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h2466
  have h2465 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h2466
    exact (inferInstance))
  exact h2465

private theorem condition1280 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) :=
    by
  have h2467 : Nonempty (WithTopology Bool ⊤) := condition1279
  let : Nonempty (WithTopology Bool ⊤) := h2467
  have h2468 : Nonempty TopologyByExample.LongLine := condition1243
  let : Nonempty TopologyByExample.LongLine := h2468
  have h2464 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := inferInstance
  exact h2464

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(T0Space (sp48)) :=
  have _h2463 : Nonempty unitInterval := condition1220
  have _h2469 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact956 («conditional_rule.product-t0» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(T1Space (sp48)) :=
  have _h2472 : Nonempty unitInterval := condition1220
  have _h2473 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact958 («conditional_rule.product-t1» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(T2Space (sp48)) :=
  have _h2476 : Nonempty unitInterval := condition1220
  have _h2477 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact959 («conditional_rule.product-t2» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(T25Space (sp48)) :=
  have _h2480 : Nonempty unitInterval := condition1220
  have _h2481 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact967 («conditional_rule.product-urysohn» (X := (unitInterval)) (Y
    := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  have _h2484 : Nonempty unitInterval := condition1220
  have _h2485 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact933 («conditional_rule.product-functionally-hausdorff» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : RegularSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1091 Shared02.fact951 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X := (unitInterval)) (Y := ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : CompletelyRegularSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1092 Shared02.fact923 (fun _ _ ↦
    «conditional_rule.product-completely-regular.forward» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

private theorem fact1288 : CountablyCompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)) :=
  propLogic95 _ _ _ _ _ Shared03.fact689 Shared03.fact447
    («conditional_rule.product-countably-compact-compact-factor» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

private theorem fact1289 : TopologyByExample.CountablyParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)) :=
  propLogic4 _ _ fact1288 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := ((WithTopology Bool ⊤)
    × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : NormalSpace (sp48) :=
  propLogic193 _ _ _ _ _ _ _ _ _ _ _ Shared01.fact1085 Shared01.fact1091 Shared01.fact1116
    Shared02.fact947 fact1289 («conditional_rule.product-normal-compact-regular-second-countable»
    (X := (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic94 _ _ _ _ _ _ _ _ _ Shared02.fact950 Shared01.fact1105 Shared01.fact1101
    Shared01.fact1083 («conditional_rule.product-first-countable-not-completely-normal» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(PerfectlyNormalSpace (sp48)) :=
  have _h2500 : Nonempty unitInterval := condition1220
  propLogic32 _ _ Shared02.fact950 («conditional_rule.product-perfectly-normal-second-factor» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : PreconnectedSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1094 Shared02.fact925 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (unitInterval)) (Y := ((WithTopology Bool ⊤)
    × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1113 Shared02.fact949 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (unitInterval)) (Y := ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1080 Shared02.fact909 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (unitInterval)) (Y := ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : LocallyConnectedSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1109 Shared02.fact938 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (unitInterval)) (Y := ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : LocallyPathConnectedSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1110 Shared02.fact939 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : TopologyByExample.LocallyArcConnectedSpace (sp48) :=
  propLogic42 _ _ _ Shared01.fact1081 Shared02.fact935 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (unitInterval)) (Y := ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine))))

private theorem fact1299 : ¬(Subsingleton ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))) :=
  propLogic1 _ _ Shared02.fact929 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  propLogic194 _ _ _ Shared01.fact1117 fact1299
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact1300 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h2521 : Nonempty unitInterval := condition1220
  have _h2522 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact955 («conditional_rule.product-strongly-connected» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  have _h2525 : Nonempty unitInterval := condition1220
  have _h2526 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact963 («conditional_rule.product-totally-path-disconnected» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1304 : ¬(TotallyDisconnectedSpace (sp48)) :=
  have _h2529 : Nonempty unitInterval := condition1220
  have _h2530 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact961 («conditional_rule.product-totally-disconnected» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(TotallySeparatedSpace (sp48)) :=
  have _h2533 : Nonempty unitInterval := condition1220
  have _h2534 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact965 («conditional_rule.product-totally-separated» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h2537 : Nonempty unitInterval := condition1220
  have _h2538 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact969 («conditional_rule.product-zero-dimensional» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  have _h2541 : Nonempty unitInterval := condition1220
  have _h2542 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact952 («conditional_rule.product-scattered» (X := (unitInterval))
    (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(DiscreteTopology (sp48)) :=
  have _h2545 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic28 _ _ Shared01.fact1083 («conditional_rule.product-discrete-first-factor» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  have _h2548 : Nonempty unitInterval := condition1220
  have _h2549 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact944 («conditional_rule.product-metrizable» (X := (unitInterval))
    (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  have _h2552 : Nonempty unitInterval := condition1220
  have _h2553 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact917 («conditional_rule.product-completely-metrizable» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : TopologyByExample.CountablyMetacompactSpace (sp48) :=
  propLogic195 _ _ _ _ _ Shared01.fact1085 Shared02.fact927
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (unitInterval)) (Y :=
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(CompactSpace (sp48)) :=
  have _h2558 : Nonempty unitInterval := condition1220
  have _h2559 : Nonempty ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) := condition1280
  propLogic157 _ _ _ Shared02.fact911 («conditional_rule.product-compact» (X := (unitInterval)) (Y
    := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(ParacompactSpace (sp48)) :=
  have _h2562 : Nonempty unitInterval := condition1220
  propLogic32 _ _ Shared02.fact948 («conditional_rule.product-paracompact-second-factor» (X :=
    (unitInterval)) (Y := ((WithTopology Bool ⊤) × (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : T0Space (sp64) :=
  propLogic49 _ _ _ Shared01.fact1119 Shared00.fact133 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : T1Space (sp64) :=
  propLogic49 _ _ _ Shared01.fact1105 Shared03.fact411 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : T2Space (sp64) :=
  propLogic49 _ _ _ Shared01.fact1104 Shared03.fact410 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : T25Space (sp64) :=
  propLogic49 _ _ _ Shared01.fact1123 Shared00.fact682 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : TopologyByExample.FunctionallyHausdorffSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1103 Shared00.fact673 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : TopologyByExample.LocallyArcConnectedSpace (sp64) :=
  propLogic49 _ _ _ Shared01.fact1081 Shared03.fact418 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic194 _ _ _ Shared01.fact1117 Shared00.fact677
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (unitInterval)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic1 _ _ fact1320 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h2581 : Nonempty unitInterval := condition1220
  have _h2582 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared02.fact954 («conditional_rule.product-strongly-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  have _h2585 : Nonempty unitInterval := condition1220
  have _h2586 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared02.fact908 («conditional_rule.product-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(TotallyDisconnectedSpace (sp64)) :=
  have _h2589 : Nonempty unitInterval := condition1220
  have _h2590 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared00.fact678 («conditional_rule.product-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(TotallySeparatedSpace (sp64)) :=
  have _h2593 : Nonempty unitInterval := condition1220
  have _h2594 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared00.fact680 («conditional_rule.product-totally-separated» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h2597 : Nonempty unitInterval := condition1220
  have _h2598 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared02.fact968 («conditional_rule.product-zero-dimensional» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  have _h2601 : Nonempty unitInterval := condition1220
  have _h2602 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared00.fact130 («conditional_rule.product-scattered» (X := (unitInterval)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(DiscreteTopology (sp64)) :=
  have _h2605 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic28 _ _ Shared01.fact1083 («conditional_rule.product-discrete-first-factor» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  have _h2608 : Nonempty unitInterval := condition1220
  have _h2609 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared02.fact906 («conditional_rule.product-metrizable» (X := (unitInterval))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  have _h2612 : Nonempty unitInterval := condition1220
  have _h2613 : Nonempty TopologyByExample.LongLine := condition1243
  propLogic93 _ _ _ Shared00.fact671 («conditional_rule.product-completely-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : T0Space (sp31) :=
  propLogic178 _ _ fact1015 fact1015 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : T1Space (sp31) :=
  propLogic178 _ _ fact1014 fact1014 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(T2Space (sp31)) :=
  propLogic179 _ _ fact1018 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(T25Space (sp31)) :=
  propLogic179 _ _ fact1020 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic179 _ _ fact1022 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(RegularSpace (sp31)) :=
  propLogic179 _ _ fact1024 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(CompletelyRegularSpace (sp31)) :=
  propLogic179 _ _ fact1026 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(NormalSpace (sp31)) :=
  propLogic179 _ _ fact1029 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(CompletelyNormalSpace (sp31)) :=
  propLogic179 _ _ fact1031 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic179 _ _ fact1033 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(PreconnectedSpace (sp31)) :=
  have _h2636 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  have _h2637 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  have _h2640 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  have _h2641 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic0 _ _ fact1342 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(LocallyConnectedSpace (sp31)) :=
  propLogic179 _ _ fact1040 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic179 _ _ fact1042 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1042 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic179 _ _ fact1346 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic0 _ _ fact1341 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1349 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic1 _ _ fact1348 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  have _h2658 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  have _h2659 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint :=
  propLogic36 _ _ _ fact1014 fact1038 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : TopologyByExample.TotallyPathDisconnectedSpace (sp31) :=
  propLogic178 _ _ fact1351 fact1351 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : PreconnectedSpace TopologyByExample.UltrafilterCap.fanPoint :=
  propLogic4 _ _ fact1038 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCap.fanPoint) :=
    TopologyByExample.UltrafilterCap.not_hasDispersionPoint

private theorem fact1355 : ¬(Subsingleton TopologyByExample.UltrafilterCap.fanPoint) :=
  have _h2670 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic1 _ _ fact1354 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(TotallyDisconnectedSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic9 _ _ _ fact1353 fact1355 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic179 _ _ fact1356 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : ¬(TotallySeparatedSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic1 _ _ fact1018 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic179 _ _ fact1358 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : ¬(ZeroDimensionalSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic48 _ _ _ fact1015 fact1358 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic179 _ _ fact1360 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic11 _ _ _ fact1038 fact1039 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic179 _ _ fact1362 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(DiscreteTopology TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1051 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(DiscreteTopology (sp31)) :=
  propLogic179 _ _ fact1364 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic179 _ _ fact1051 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic179 _ _ fact1058 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic178 _ _ fact1060 fact1060 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(CompactSpace (sp31)) :=
  propLogic179 _ _ fact1063 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(ParacompactSpace (sp31)) :=
  propLogic179 _ _ fact1062 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

private theorem fact1371 : TopologyByExample.HasClosedPoint
    TopologyByExample.UltrafilterCap.fanPoint :=
  have _h2702 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic3 _ _ fact1014 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : T0Space (sp10) :=
  propLogic203 _ _ _ fact1371 fact1371 fact1015 fact1015 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : T1Space (sp10) :=
  propLogic203 _ _ _ fact1371 fact1371 fact1014 fact1014 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(T2Space (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1018 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(T25Space (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1020 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1022 («conditional_rule.wedge-functionally-hausdorff» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(RegularSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1024 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(CompletelyRegularSpace (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1026 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(NormalSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1029 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1031 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1033 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : PreconnectedSpace (sp10) :=
  propLogic207 _ _ _ fact1371 fact1371 fact1353 fact1353 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic11 _ _ _ fact1038 fact1039 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1383 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1383 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1385 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1387 : ¬(LocallyConnectedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1040 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1042 («conditional_rule.wedge-locally-path-connected» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1346 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

private theorem condition1390 : Nontrivial TopologyByExample.UltrafilterCap.fanPoint := by
  have h2740 : Nontrivial TopologyByExample.UltrafilterCap.fanPoint := inferInstance
  exact h2740

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h2741 : Nontrivial TopologyByExample.UltrafilterCap.fanPoint := condition1390
  propLogic208 _ _ _ _ fact1371 fact1371 fact1353 fact1353 fact1354
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact1391 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1039 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : TopologyByExample.TotallyPathDisconnectedSpace (sp10) :=
  propLogic203 _ _ _ fact1371 fact1371 fact1351 fact1351
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1356 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1358 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1360 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1362 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : ¬(DiscreteTopology (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1364 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1051 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1058 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic207 _ _ _ fact1371 fact1371 fact1060 fact1060
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(CompactSpace (sp10)) :=
  propLogic206 _ _ _ fact1371 fact1371 fact1063 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(ParacompactSpace (sp10)) :=
  propLogic205 _ _ _ fact1371 fact1371 fact1062 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : T0Space (sp46) :=
  propLogic64 _ _ fact640 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : T1Space (sp46) :=
  propLogic64 _ _ fact644 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : T2Space (sp46) :=
  propLogic3 _ _ fact647 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : T25Space (sp46) :=
  propLogic64 _ _ fact646 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic62 _ _ fact650 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : RegularSpace (sp46) :=
  propLogic64 _ _ fact642 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic28 _ _ fact653 («conditional_rule.pathless-cone-completely-regular-reflection» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(NormalSpace (sp46)) :=
  propLogic32 _ _ fact657 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(CompletelyNormalSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic0 _ _ fact658 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(CompletelyNormalSpace (sp46)) :=
  propLogic28 _ _ fact1413 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(PerfectlyNormalSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic1 _ _ fact657 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic28 _ _ fact1415 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : PreconnectedSpace (sp46) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : TopologyByExample.TotallyPathDisconnectedSpace (sp46) :=
  propLogic3 _ _ fact673 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  have _h2800 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic24 _ _ fact647 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

private theorem fact1420 : ¬(Subsingleton (sp46)) :=
  propLogic1 _ _ fact1419 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1421 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  propLogic2 _ _ _ fact1418 fact1420 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1422 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1421 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

private theorem fact1423 : ¬(FirstCountableTopology TopologyByExample.ThomasCorkscrew.Space) :=
    TopologyByExample.ThomasCorkscrew.not_firstCountableTopology

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic1 _ _ fact1423 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(DiscreteTopology TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic0 _ _ fact1424 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : ¬(LocallyConnectedSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic39 _ _ _ fact672 fact1425 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : ¬(LocallyConnectedSpace (sp46)) :=
  propLogic28 _ _ fact1426 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic1 _ _ fact1427 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact1428 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic1 _ _ fact1419 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp46)))

private theorem fact1431 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
    TopologyByExample.ThomasCorkscrew.not_pseudocompactSpace

private theorem fact1432 : ¬(TopologyByExample.PseudocompactSpace (sp46)) :=
  propLogic28 _ _ fact1431 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  propLogic1 _ _ fact1432 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp46)))

private theorem fact1434 : ¬(CountablyCompactSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic0 _ _ fact657 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(CompactSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic0 _ _ fact1434 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

private theorem fact1436 : ¬(WeaklyLocallyCompactSpace (sp46)) :=
  propLogic32 _ _ fact1435 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(DiscreteTopology (sp46)) :=
  propLogic0 _ _ fact1436 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic9 _ _ _ fact1417 fact1437 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic1 _ _ fact1409 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic1 _ _ fact1411 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic8 _ _ _ fact1406 fact1438 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic0 _ _ fact1416 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic0 _ _ fact1442 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic33 _ _ fact656 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(CompactSpace (sp46)) :=
  propLogic23 _ _ fact1435 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(ParacompactSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic1 _ _ fact657 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : ¬(ParacompactSpace (sp46)) :=
  propLogic23 _ _ fact1446 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : T2Space TopologyByExample.SwingleArensGlobal :=
    TopologyByExample.SwingleArensGlobal.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : T1Space TopologyByExample.SwingleArensGlobal :=
  propLogic3 _ _ fact1448 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : T0Space TopologyByExample.SwingleArensGlobal :=
  propLogic3 _ _ fact1449 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(T25Space TopologyByExample.SwingleArensGlobal) :=
    TopologyByExample.SwingleArensGlobal.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1451 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(RegularSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic12 _ _ _ fact1450 fact1451 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(CompletelyRegularSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic38 _ _ _ fact1450 fact1452 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SwingleArensGlobal)))

private theorem fact1455 : R0Space TopologyByExample.SwingleArensGlobal :=
  propLogic3 _ _ fact1449 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(NormalSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic39 _ _ _ fact1455 fact1454 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(CompletelyNormalSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1456 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(PerfectlyNormalSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic1 _ _ fact1457 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : TopologyByExample.BiconnectedSpace TopologyByExample.SwingleArensGlobal
    := TopologyByExample.SwingleArensGlobal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : PreconnectedSpace TopologyByExample.SwingleArensGlobal :=
  propLogic4 _ _ fact1459 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleArensGlobal) :=
    TopologyByExample.SwingleArensGlobal.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic11 _ _ _ fact1459 fact1461 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1462 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1464 : ¬(LocallyConnectedSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic11 _ _ _ fact1459 fact1461 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1465 : ¬(LocallyPathConnectedSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic1 _ _ fact1464 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1465 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleArensGlobal) :=
    TopologyByExample.SwingleArensGlobal.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleArensGlobal :=
  propLogic41 _ _ _ fact1459 fact1448 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

private theorem condition1469 : Nonempty TopologyByExample.SwingleArensGlobal := by
  have h2886 : Nonempty TopologyByExample.SwingleArensGlobal :=
    TopologyByExample.SwingleArensGlobal.nonempty
  exact h2886

private theorem fact1470 : ¬(Subsingleton TopologyByExample.SwingleArensGlobal) :=
  have _h2887 : Nonempty TopologyByExample.SwingleArensGlobal := condition1469
  propLogic1 _ _ fact1467 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(TotallyDisconnectedSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic9 _ _ _ fact1460 fact1470 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(TotallySeparatedSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1451 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(ZeroDimensionalSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic48 _ _ _ fact1450 fact1472 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic11 _ _ _ fact1459 fact1461 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(DiscreteTopology TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1464 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.SwingleArensGlobal)))

private theorem fact1476 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic1 _ _ fact1452 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1476 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleArensGlobal) :=
  propLogic0 _ _ fact1477 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleArensGlobal :=
    TopologyByExample.SwingleArensGlobal.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : ¬(CompactSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic188 _ _ _ _ fact1448 fact1459 fact1470 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : ¬(ParacompactSpace TopologyByExample.SwingleArensGlobal) :=
  propLogic39 _ _ _ fact1448 fact1456 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.SwingleArensGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : T25Space TopologyByExample.SwingleScottGlobal :=
    TopologyByExample.SwingleScottGlobal.t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : T2Space TopologyByExample.SwingleScottGlobal :=
  propLogic3 _ _ fact1482 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : T1Space TopologyByExample.SwingleScottGlobal :=
  propLogic3 _ _ fact1483 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : T0Space TopologyByExample.SwingleScottGlobal :=
  propLogic3 _ _ fact1484 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwingleScottGlobal) :=
    TopologyByExample.SwingleScottGlobal.not_functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(RegularSpace TopologyByExample.SwingleScottGlobal) :=
    TopologyByExample.SwingleScottGlobal.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(CompletelyRegularSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1487 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SwingleScottGlobal)))

private theorem fact1489 : R0Space TopologyByExample.SwingleScottGlobal :=
  propLogic3 _ _ fact1484 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(NormalSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic39 _ _ _ fact1489 fact1488 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(CompletelyNormalSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1490 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(PerfectlyNormalSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic1 _ _ fact1491 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : TopologyByExample.BiconnectedSpace TopologyByExample.SwingleScottGlobal
    := TopologyByExample.SwingleScottGlobal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : PreconnectedSpace TopologyByExample.SwingleScottGlobal :=
  propLogic4 _ _ fact1493 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleScottGlobal) :=
    TopologyByExample.SwingleScottGlobal.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwingleScottGlobal) :=
  propLogic11 _ _ _ fact1493 fact1495 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1496 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(LocallyConnectedSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic11 _ _ _ fact1493 fact1495 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(LocallyPathConnectedSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic1 _ _ fact1498 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1499 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleScottGlobal) :=
    TopologyByExample.SwingleScottGlobal.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleScottGlobal :=
  propLogic41 _ _ _ fact1493 fact1483 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

private theorem condition1503 : Nonempty TopologyByExample.SwingleScottGlobal := by
  have h2940 : Nonempty TopologyByExample.SwingleScottGlobal :=
    TopologyByExample.SwingleScottGlobal.nonempty
  exact h2940

private theorem fact1504 : ¬(Subsingleton TopologyByExample.SwingleScottGlobal) :=
  have _h2941 : Nonempty TopologyByExample.SwingleScottGlobal := condition1503
  propLogic1 _ _ fact1501 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : ¬(TotallyDisconnectedSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic9 _ _ _ fact1494 fact1504 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : ¬(TotallySeparatedSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic1 _ _ fact1486 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(ZeroDimensionalSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic1 _ _ fact1488 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1508 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwingleScottGlobal) :=
  propLogic11 _ _ _ fact1493 fact1495 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1487 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(DiscreteTopology TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1509 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleScottGlobal) :=
  propLogic0 _ _ fact1509 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleScottGlobal :=
    TopologyByExample.SwingleScottGlobal.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : ¬(CompactSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic188 _ _ _ _ fact1483 fact1493 fact1504 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(ParacompactSpace TopologyByExample.SwingleScottGlobal) :=
  propLogic39 _ _ _ fact1483 fact1490 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.SwingleScottGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwinglePowerGlobal :=
    TopologyByExample.SwinglePowerGlobal.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : T25Space TopologyByExample.SwinglePowerGlobal :=
  propLogic4 _ _ fact1515 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : T2Space TopologyByExample.SwinglePowerGlobal :=
  propLogic3 _ _ fact1516 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : T1Space TopologyByExample.SwinglePowerGlobal :=
  propLogic3 _ _ fact1517 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : T0Space TopologyByExample.SwinglePowerGlobal :=
  propLogic3 _ _ fact1518 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(RegularSpace TopologyByExample.SwinglePowerGlobal) :=
    TopologyByExample.SwinglePowerGlobal.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(CompletelyRegularSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic0 _ _ fact1520 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

private theorem fact1522 : R0Space TopologyByExample.SwinglePowerGlobal :=
  propLogic3 _ _ fact1518 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(NormalSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic39 _ _ _ fact1522 fact1521 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(CompletelyNormalSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic0 _ _ fact1523 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(PerfectlyNormalSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic1 _ _ fact1524 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : TopologyByExample.BiconnectedSpace TopologyByExample.SwinglePowerGlobal
    := TopologyByExample.SwinglePowerGlobal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : PreconnectedSpace TopologyByExample.SwinglePowerGlobal :=
  propLogic4 _ _ fact1526 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwinglePowerGlobal) :=
    TopologyByExample.SwinglePowerGlobal.not_hasDispersionPoint

private theorem condition1529 : Nonempty TopologyByExample.SwinglePowerGlobal := by
  have h2983 : Nonempty TopologyByExample.SwinglePowerGlobal :=
    TopologyByExample.SwinglePowerGlobal.nonempty
  exact h2983

private theorem fact1530 : ¬(Subsingleton TopologyByExample.SwinglePowerGlobal) :=
  have _h2984 : Nonempty TopologyByExample.SwinglePowerGlobal := condition1529
  propLogic1 _ _ fact1528 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic12 _ _ _ fact1526 fact1530 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic7 _ _ _ fact1517 fact1531 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic66 _ _ _ fact1515 fact1530 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : ¬(LocallyConnectedSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic11 _ _ _ fact1526 fact1533 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : ¬(LocallyPathConnectedSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic1 _ _ fact1534 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic0 _ _ fact1520 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : ¬(DiscreteTopology TopologyByExample.SwinglePowerGlobal) :=
  propLogic0 _ _ fact1536 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic9 _ _ _ fact1526 fact1537 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwinglePowerGlobal :=
  propLogic41 _ _ _ fact1526 fact1517 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1540 : ¬(TotallyDisconnectedSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic9 _ _ _ fact1527 fact1530 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(TotallySeparatedSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic1 _ _ fact1540 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(ZeroDimensionalSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic1 _ _ fact1521 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic11 _ _ _ fact1526 fact1533 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic0 _ _ fact1536 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwinglePowerGlobal :=
    TopologyByExample.SwinglePowerGlobal.countablyMetacompactSpace

private theorem fact1546 : ¬(TopologyByExample.RealcompactSpace
    TopologyByExample.SwinglePowerGlobal) :=
  propLogic1 _ _ fact1521 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(CompactSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic38 _ _ _ fact1517 fact1546 (fun _ _ ↦
    «conditional_rule.compact-hausdorff-implies-realcompact» (X :=
    (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(ParacompactSpace TopologyByExample.SwinglePowerGlobal) :=
  propLogic39 _ _ _ fact1517 fact1523 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.SwinglePowerGlobal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : T1Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : T0Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
  propLogic3 _ _ fact1549 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(T2Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.not_t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(T25Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic1 _ _ fact1551 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1552 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(RegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic12 _ _ _ fact1550 fact1552 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(CompletelyRegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1554 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.stronglyConnectedSpace

private theorem condition1557 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals := by
  have h3031 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals := inferInstance
  exact h3031

private theorem fact1558 : TopologyByExample.HasClosedPoint
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
  have _h3032 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals := condition1557
  propLogic3 _ _ fact1549 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(ParacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
    TopologyByExample.CompactParacompactProfiles.ultrafilterDoubledRationals_not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(CompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1559 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

private theorem fact1561 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic10 _ _ _ fact1558 fact1560 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : ¬(NormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic8 _ _ _ fact1556 fact1561 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1563 : ¬(CompletelyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1562 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1564 : ¬(PerfectlyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic1 _ _ fact1563 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : PreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
  propLogic3 _ _ fact1556 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : TopologyByExample.BiconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
  propLogic36 _ _ _ fact1549 fact1566 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.not_hasDispersionPoint

private theorem fact1569 : ¬(Subsingleton
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  have _h3048 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals := condition1557
  propLogic1 _ _ fact1568 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic2 _ _ _ fact1567 fact1569 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic12 _ _ _ fact1566 fact1569 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : ¬(LocallyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : ¬(LocallyPathConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic1 _ _ fact1572 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1573 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(DiscreteTopology
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1572 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(TotallyDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic9 _ _ _ fact1565 fact1575 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(TotallySeparatedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic1 _ _ fact1551 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1578 : ¬(ZeroDimensionalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic48 _ _ _ fact1550 fact1577 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1579 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic209 _ _ _ _ fact1566 fact1568 fact1572 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1551 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals) :=
  propLogic0 _ _ fact1580 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRationals.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : T2Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : T1Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
  propLogic3 _ _ fact1583 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1585 : T0Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
  propLogic3 _ _ fact1584 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(T25Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic0 _ _ fact1586 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(RegularSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic12 _ _ _ fact1585 fact1586 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic38 _ _ _ fact1585 fact1587 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.biconnectedSpace

private theorem fact1592 : ¬(Subsingleton TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic12 _ _ _ fact1591 fact1592 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic7 _ _ _ fact1583 fact1593 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

private theorem fact1595 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic1 _ _ fact1594 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(NormalSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic8 _ _ _ fact1590 fact1595 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic0 _ _ fact1596 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic1 _ _ fact1597 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : PreconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
  propLogic3 _ _ fact1590 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic54 _ _ _ _ fact1591 fact1583 fact1592 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic1 _ _ fact1600 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic35 _ _ _ _ fact1599 fact1583 fact1593 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
  propLogic41 _ _ _ fact1591 fact1583 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic9 _ _ _ fact1599 fact1592 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1606 : ¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic0 _ _ fact1586 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1607 : ¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic48 _ _ _ fact1585 fact1606 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1608 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic209 _ _ _ _ fact1591 fact1603 fact1600 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)) (h2 := h2))

private theorem fact1609 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic236 _ _ _ _ fact1583 fact1591 fact1592 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : ¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic0 _ _ fact1609 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

private theorem fact1611 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic1 _ _ fact1587 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic0 _ _ fact1611 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic0 _ _ fact1612 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : ¬(CompactSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic188 _ _ _ _ fact1583 fact1591 fact1592 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : ¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn) :=
  propLogic39 _ _ _ fact1583 fact1596 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohn)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1617 : T25Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : T2Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
  propLogic3 _ _ fact1617 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : T1Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
  propLogic3 _ _ fact1618 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : T0Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
  propLogic3 _ _ fact1619 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.stronglyConnectedSpace

private theorem fact1622 : ¬(Subsingleton
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic12 _ _ _ fact1621 fact1622 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1624 : ¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : ¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic0 _ _ fact1624 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic12 _ _ _ fact1626 fact1622 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic7 _ _ _ fact1618 fact1627 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

private theorem fact1629 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic1 _ _ fact1628 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : ¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic8 _ _ _ fact1621 fact1629 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : ¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic0 _ _ fact1630 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : ¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic1 _ _ fact1631 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
  propLogic3 _ _ fact1621 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : ¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic54 _ _ _ _ fact1626 fact1618 fact1622 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic1 _ _ fact1634 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic35 _ _ _ _ fact1633 fact1618 fact1627 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
  propLogic41 _ _ _ fact1626 fact1618 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic9 _ _ _ fact1633 fact1622 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1640 : ¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic1 _ _ fact1623 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic1 _ _ fact1625 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic8 _ _ _ fact1619 fact1639 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic0 _ _ fact1624 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic0 _ _ fact1643 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic0 _ _ fact1643 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : ¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic188 _ _ _ _ fact1618 fact1626 fact1622 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice) :=
  propLogic39 _ _ _ fact1618 fact1630 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLattice)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : T1Space TopologyByExample.UltrafilterCorkscrewTreeUnit :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : T0Space TopologyByExample.UltrafilterCorkscrewTreeUnit :=
  propLogic3 _ _ fact1649 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : RegularSpace TopologyByExample.UltrafilterCorkscrewTreeUnit :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : T25Space TopologyByExample.UltrafilterCorkscrewTreeUnit :=
  propLogic36 _ _ _ fact1650 fact1651 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : T2Space TopologyByExample.UltrafilterCorkscrewTreeUnit :=
  propLogic3 _ _ fact1652 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.stronglyConnectedSpace

private theorem fact1655 : ¬(Subsingleton TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic12 _ _ _ fact1654 fact1655 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic38 _ _ _ fact1650 fact1656 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

private theorem fact1658 : R0Space TopologyByExample.UltrafilterCorkscrewTreeUnit :=
  propLogic3 _ _ fact1649 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(NormalSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic39 _ _ _ fact1658 fact1657 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(CompletelyNormalSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)
    :=
  propLogic0 _ _ fact1659 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(PerfectlyNormalSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic1 _ _ fact1660 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : PreconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit :=
  propLogic3 _ _ fact1654 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1664 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit :=
  propLogic36 _ _ _ fact1649 fact1663 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1665 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic2 _ _ _ fact1664 fact1655 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1666 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic12 _ _ _ fact1663 fact1655 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

private theorem fact1667 : ¬(IndiscreteTopology TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic38 _ _ _ fact1650 fact1655 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

private theorem fact1668 : ¬(PreirreducibleSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic38 _ _ _ fact1651 fact1667 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(LocallyConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)
    :=
  propLogic143 _ _ _ _ fact1649 fact1663 fact1668 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic11 _ _ _ fact1662 fact1665 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(DiscreteTopology TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic66 _ _ _ fact1662 fact1655 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1672 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic9 _ _ _ fact1663 fact1671 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic9 _ _ _ fact1662 fact1655 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : ¬(TotallySeparatedSpace TopologyByExample.UltrafilterCorkscrewTreeUnit)
    :=
  propLogic1 _ _ fact1656 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : ¬(ZeroDimensionalSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic1 _ _ fact1657 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic8 _ _ _ fact1649 fact1674 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

private theorem fact1678 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic1 _ _ fact1656 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic0 _ _ fact1678 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic0 _ _ fact1679 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit :=
    TopologyByExample.UltrafilterCorkscrewTreeUnit.countablyMetacompactSpace

private theorem fact1682 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic27 _ _ _ fact1651 fact1657 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : ¬(CompactSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic0 _ _ fact1682 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : ¬(ParacompactSpace TopologyByExample.UltrafilterCorkscrewTreeUnit) :=
  propLogic39 _ _ _ fact1653 fact1659 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeUnit)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : T0Space (sp66) :=
  propLogic14 _ _ Shared02.fact1182 («conditional_rule.countable-power-t0» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : T0Space (sp43) :=
  propLogic138 _ _ _ Shared03.fact1152 fact1685 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : T1Space (sp66) :=
  propLogic14 _ _ Shared02.fact1181 («conditional_rule.countable-power-t1» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : T1Space (sp43) :=
  propLogic138 _ _ _ Shared03.fact1165 fact1687 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(T2Space (sp66)) :=
  propLogic13 _ _ Shared02.fact1177 («conditional_rule.countable-power-t2» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(T2Space (sp43)) :=
  propLogic97 _ _ _ fact1689 («conditional_rule.sum-t2» (X := (TopologyByExample.OmegaOne)) (Y :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : ¬(T25Space (sp66)) :=
  propLogic13 _ _ Shared02.fact1178 («conditional_rule.countable-power-urysohn» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : ¬(T25Space (sp43)) :=
  propLogic97 _ _ _ fact1691 («conditional_rule.sum-urysohn» (X := (TopologyByExample.OmegaOne)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  propLogic13 _ _ Shared02.fact1179 («conditional_rule.countable-power-functionally-hausdorff» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic97 _ _ _ fact1693 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(RegularSpace (sp66)) :=
  propLogic13 _ _ Shared02.fact1175 («conditional_rule.countable-power-regular» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(RegularSpace (sp43)) :=
  propLogic97 _ _ _ fact1695 («conditional_rule.sum-regular» (X := (TopologyByExample.OmegaOne)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(CompletelyRegularSpace (sp66)) :=
  propLogic13 _ _ Shared02.fact1176 («conditional_rule.countable-power-completely-regular» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic97 _ _ _ fact1697 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(NormalSpace (sp66)) :=
  propLogic32 _ _ fact613 («conditional_rule.countable-power-normal» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(NormalSpace (sp43)) :=
  propLogic97 _ _ _ fact1699 («conditional_rule.sum-normal» (X := (TopologyByExample.OmegaOne)) (Y
    := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(CompletelyNormalSpace TopologyByExample.TwoLimitSequence) :=
  propLogic0 _ _ fact613 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic32 _ _ fact1701 («conditional_rule.countable-power-completely-normal» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic97 _ _ _ fact1702 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(PerfectlyNormalSpace TopologyByExample.TwoLimitSequence) :=
  propLogic1 _ _ fact1701 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic32 _ _ fact1704 («conditional_rule.countable-power-perfectly-normal» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1706 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic97 _ _ _ fact1705 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1707 : TotallyDisconnectedSpace (sp66) :=
  propLogic14 _ _ Shared02.fact1183 («conditional_rule.countable-power-totally-disconnected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : TotallyDisconnectedSpace (sp43) :=
  propLogic138 _ _ _ Shared03.fact1168 fact1707 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

private theorem fact1709 : ¬(Subsingleton TopologyByExample.TwoLimitSequence) :=
  propLogic1 _ _ fact16 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(DiscreteTopology (sp66)) :=
  propLogic16 _ _ fact1709 («conditional_rule.countable-power-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : ¬(DiscreteTopology (sp43)) :=
  propLogic97 _ _ _ fact1710 («conditional_rule.sum-discrete» (X := (TopologyByExample.OmegaOne))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : ¬(PreconnectedSpace (sp43)) :=
  propLogic38 _ _ _ fact1708 fact1711 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  propLogic1 _ _ fact1712 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact1713 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(PreconnectedSpace TopologyByExample.TwoLimitSequence) :=
  propLogic38 _ _ _ Shared02.fact1183 fact16 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(LocallyConnectedSpace (sp66)) :=
  propLogic20 _ _ _ fact1715 («conditional_rule.countable-power-locally-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : ¬(LocallyConnectedSpace (sp43)) :=
  propLogic97 _ _ _ fact1716 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.TwoLimitSequence) :=
  propLogic1 _ _ fact1715 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic19 _ _ _ fact1718 («conditional_rule.countable-power-locally-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic97 _ _ _ fact1719 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1719 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic97 _ _ _ fact1721 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic0 _ _ fact1712 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1723 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.TwoLimitSequence) :=
  propLogic1 _ _ fact1715 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  propLogic13 _ _ fact1725 («conditional_rule.countable-power-strongly-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic170 _ _ _ fact1726 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : TopologyByExample.TotallyPathDisconnectedSpace (sp66) :=
  propLogic14 _ _ Shared02.fact1184 («conditional_rule.countable-power-totally-path-disconnected»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : TopologyByExample.TotallyPathDisconnectedSpace (sp43) :=
  propLogic138 _ _ _ Shared03.fact1170 fact1728 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic13 _ _ Shared02.fact1185 («conditional_rule.countable-power-totally-separated» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic97 _ _ _ fact1730 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic13 _ _ fact630 («conditional_rule.countable-power-zero-dimensional» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic97 _ _ _ fact1732 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic16 _ _ fact1709 («conditional_rule.countable-power-scattered» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic97 _ _ _ fact1734 («conditional_rule.sum-scattered» (X := (TopologyByExample.OmegaOne))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.TwoLimitSequence) :=
  propLogic0 _ _ Shared02.fact1177 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic13 _ _ fact1736 («conditional_rule.countable-power-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic97 _ _ _ fact1737 («conditional_rule.sum-metrizable» (X := (TopologyByExample.OmegaOne))
    (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.TwoLimitSequence) :=
  propLogic0 _ _ fact1736 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic13 _ _ fact1739 («conditional_rule.countable-power-completely-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic97 _ _ _ fact1740 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : CompactSpace (sp66) :=
  propLogic14 _ _ fact856 («conditional_rule.countable-power-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

private theorem fact1743 : CountablyCompactSpace (sp66) :=
  propLogic4 _ _ fact1742 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (sp66)))

private theorem fact1744 : TopologyByExample.CountablyParacompactSpace (sp66) :=
  propLogic4 _ _ fact1743 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic3 _ _ fact1744 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1746 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic138 _ _ _ Shared03.fact1149 fact1745 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(CompactSpace (sp43)) :=
  propLogic100 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(ParacompactSpace (sp43)) :=
  propLogic100 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : T0Space (sp62) :=
  propLogic137 _ _ _ Shared03.fact784 fact640 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : T1Space (sp62) :=
  propLogic137 _ _ _ Shared03.fact760 fact644 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : T2Space (sp62) :=
  propLogic137 _ _ _ Shared03.fact759 fact647 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : T25Space (sp62) :=
  propLogic137 _ _ _ Shared03.fact1060 fact646 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic93 _ _ _ fact650 («conditional_rule.sum-functionally-hausdorff» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : RegularSpace (sp62) :=
  propLogic137 _ _ _ Shared03.fact780 fact642 («conditional_rule.sum-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic93 _ _ _ fact653 («conditional_rule.sum-completely-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : ¬(NormalSpace (sp62)) :=
  propLogic93 _ _ _ fact658 («conditional_rule.sum-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic93 _ _ _ fact1413 («conditional_rule.sum-completely-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic93 _ _ _ fact1415 («conditional_rule.sum-perfectly-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

private theorem condition1759 : Nonempty ℚ := by
  have h3382 : Nonempty ℚ := inferInstance
  exact h3382

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : ¬(PreconnectedSpace (sp62)) :=
  have _h3383 : Nonempty ℚ := condition1759
  have _h3384 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h3387 : Nonempty ℚ := condition1759
  have _h3388 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact1761 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(LocallyConnectedSpace (sp62)) :=
  propLogic68 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic68 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic68 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1766 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact1760 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic1 _ _ fact1766 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h3403 : Nonempty ℚ := condition1759
  have _h3404 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : TopologyByExample.TotallyPathDisconnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared03.fact1059 fact673 («conditional_rule.sum-totally-path-disconnected» (X
    := (ℚ)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : TotallyDisconnectedSpace (sp62) :=
  propLogic137 _ _ _ Shared03.fact786 fact672 («conditional_rule.sum-totally-disconnected» (X :=
    (ℚ)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic93 _ _ _ fact676 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic93 _ _ _ fact678 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic68 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(DiscreteTopology (sp62)) :=
  propLogic68 _ _ _ Shared03.fact789 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic93 _ _ _ fact1424 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic68 _ _ _ Shared03.fact1050 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : TopologyByExample.CountablyMetacompactSpace (sp62) :=
  propLogic137 _ _ _ Shared03.fact1054 fact656 («conditional_rule.sum-countably-metacompact» (X :=
    (ℚ)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(CompactSpace (sp62)) :=
  propLogic68 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(ParacompactSpace (sp62)) :=
  propLogic93 _ _ _ fact1446 («conditional_rule.sum-paracompact» (X := (ℚ)) (Y :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : T0Space (sp54) :=
  propLogic138 _ _ _ Shared03.fact1152 Shared02.fact1182 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : T1Space (sp54) :=
  propLogic138 _ _ _ Shared03.fact1165 Shared02.fact1181 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(T2Space (sp54)) :=
  propLogic97 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(T25Space (sp54)) :=
  propLogic97 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp54)) :=
  propLogic97 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : ¬(RegularSpace (sp54)) :=
  propLogic97 _ _ _ Shared02.fact1175 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(CompletelyRegularSpace (sp54)) :=
  propLogic97 _ _ _ Shared02.fact1176 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : ¬(NormalSpace (sp54)) :=
  propLogic97 _ _ _ fact613 («conditional_rule.sum-normal» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : ¬(CompletelyNormalSpace (sp54)) :=
  propLogic97 _ _ _ fact1701 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact1136 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

private theorem condition1790 : Nonempty TopologyByExample.OmegaOne := by
  have h3449 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h3449

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(PreconnectedSpace (sp54)) :=
  have _h3450 : Nonempty TopologyByExample.OmegaOne := condition1790
  have _h3451 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h3454 : Nonempty TopologyByExample.OmegaOne := condition1790
  have _h3455 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact1792 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(LocallyConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared01.fact564 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared01.fact561 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic0 _ _ fact1791 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic1 _ _ fact1797 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h3470 : Nonempty TopologyByExample.OmegaOne := condition1790
  have _h3471 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : TopologyByExample.TotallyPathDisconnectedSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact1170 Shared02.fact1184
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : TotallyDisconnectedSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact1168 Shared02.fact1183
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic97 _ _ _ Shared02.fact1185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic97 _ _ _ fact630 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : TopologyByExample.ScatteredSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact1151 Shared02.fact1180 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(DiscreteTopology (sp54)) :=
  propLogic100 _ _ _ Shared01.fact558 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact1137 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact1138 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact1149 fact859 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : ¬(CompactSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact1159 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : ¬(ParacompactSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact1160 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : ¬(NormalSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact497 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact498 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact511 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(PreconnectedSpace (sp40)) :=
  have _h3502 : Nonempty TopologyByExample.IrregularLattice := condition704
  have _h3503 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.IrregularLattice))
    (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  have _h3506 : Nonempty TopologyByExample.IrregularLattice := condition704
  have _h3507 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic0 _ _ fact1815 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact508 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact510 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact507 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1814 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1820 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  have _h3522 : Nonempty TopologyByExample.IrregularLattice := condition704
  have _h3523 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact496 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(DiscreteTopology (sp40)) :=
  propLogic100 _ _ _ Shared03.fact505 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact487 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact488 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic138 _ _ _ Shared03.fact501 fact656 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(CompactSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact484 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(ParacompactSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact503 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(PreconnectedSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic38 _ _ _ fact672 fact1425 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic1 _ _ fact1431 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic8 _ _ _ fact639 fact1831 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic0 _ _ fact1832 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic39 _ _ _ fact639 fact1425 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(LocallyPathConnectedSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic7 _ _ _ fact647 fact1834 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic8 _ _ _ fact639 fact1831 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic1 _ _ fact1836 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic0 _ _ fact1424 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : T0Space (sp33) :=
  propLogic137 _ _ _ fact774 Shared02.fact724 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : T1Space (sp33) :=
  propLogic137 _ _ _ fact777 Shared02.fact733 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : T2Space (sp33) :=
  propLogic137 _ _ _ fact776 Shared02.fact734 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : T25Space (sp33) :=
  propLogic137 _ _ _ fact781 Shared02.fact739 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : TopologyByExample.FunctionallyHausdorffSpace (sp33) :=
  propLogic137 _ _ _ fact783 Shared02.fact725 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : RegularSpace (sp33) :=
  propLogic137 _ _ _ fact788 Shared02.fact730 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : CompletelyRegularSpace (sp33) :=
  propLogic137 _ _ _ fact787 Shared02.fact716 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : NormalSpace (sp33) :=
  propLogic137 _ _ _ fact785 Shared02.fact729 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact715 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact712 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : TotallyDisconnectedSpace (sp33) :=
  propLogic137 _ _ _ fact800 Shared02.fact735 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(DiscreteTopology (sp33)) :=
  propLogic93 _ _ _ Shared02.fact721 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(PreconnectedSpace (sp33)) :=
  propLogic38 _ _ _ fact1849 fact1850 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : TopologyByExample.ScatteredSpace (sp33) :=
  propLogic137 _ _ _ fact773 Shared02.fact731 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : ¬(TopologyByExample.StronglyConnectedSpace (sp33)) :=
  propLogic254 _ _ _ Shared02.fact732 («conditional_rule.sum-strongly-connected-summands» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic8 _ _ _ fact1852 fact1853 (fun _ _ ↦
    «conditional_rule.path-connected-scattered-implies-strongly-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic0 _ _ fact1854 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact728 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact726 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact727 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(TopologyByExample.BiconnectedSpace (sp33)) :=
  propLogic8 _ _ _ fact1852 fact1853 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TopologyByExample.HasDispersionPoint (sp33)) :=
  propLogic1 _ _ fact1859 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : TopologyByExample.TotallyPathDisconnectedSpace (sp33) :=
  propLogic137 _ _ _ fact812 Shared02.fact736 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint
    (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : TotallySeparatedSpace (sp33) :=
  propLogic137 _ _ _ fact780 Shared02.fact738 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic68 _ _ _ fact801 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact713 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic93 _ _ _ Shared02.fact714 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

private theorem fact1866 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.StationaryGraph.SpaceTS := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic137 _ _ _ fact1866 Shared02.fact720 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(CompactSpace (sp33)) :=
  propLogic68 _ _ _ fact825 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : ¬(ParacompactSpace (sp33)) :=
  propLogic68 _ _ _ fact824 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := (OnePoint (TopologyByExample.MADPsiSpace))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : T0Space (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact533 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : ¬(T1Space (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact550
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : ¬(T2Space (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact529
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(T25Space (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact553
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact534
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(RegularSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact548
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(CompletelyRegularSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact535
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(NormalSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact528
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(CompletelyNormalSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact532
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(PerfectlyNormalSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact547
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : PreconnectedSpace (sp28) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact524 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : TopologyByExample.PathPreconnectedSpace (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact546 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.ArcConnectedSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact519
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(LocallyConnectedSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(LocallyPathConnectedSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact543
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : ¬(TopologyByExample.StronglyConnectedSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(TopologyByExample.BiconnectedSpace (sp28)) :=
  propLogic8 _ _ _ fact1881 fact1886 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp28)))

private theorem fact1888 : ¬(TopologyByExample.UltraconnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact527
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(TopologyByExample.HasDispersionPoint (sp28)) :=
  propLogic141 _ _ _ _ fact1881 fact1884 fact1888 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp28)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact551
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(TotallyDisconnectedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact549
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(TotallySeparatedSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact552
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(ZeroDimensionalSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact554
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(TopologyByExample.ScatteredSpace (sp28)) :=
  propLogic74 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared00.fact1059
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(DiscreteTopology (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : ¬(TopologicalSpace.MetrizableSpace (sp28)) :=
  propLogic73 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact530
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact531
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : TopologyByExample.CountablyMetacompactSpace (sp28) :=
  propLogic70 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact537 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : ¬(CompactSpace (sp28)) :=
  propLogic114 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact522
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : ParacompactSpace (sp28) :=
  propLogic72 _ _ _ _ _ Shared03.fact539 Shared03.fact373 Shared03.fact523 Shared03.fact394
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KhalimskyLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : T0Space (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact81 Shared01.fact728
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : ¬(T1Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1067 («conditional_rule.wedge-t1» (X
    := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : ¬(T2Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1069 («conditional_rule.wedge-t2» (X
    := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(T25Space (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1071
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1905 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1073
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(RegularSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1075
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1077
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : NormalSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact216 Shared01.fact723
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : CompletelyNormalSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact178 Shared01.fact713
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(PerfectlyNormalSpace (sp58)) :=
  have _h3699 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1910
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : PreconnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact182 Shared01.fact714
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact181 Shared01.fact724
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : TopologyByExample.ArcConnectedSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact78 Shared01.fact708
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(LocallyConnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact722
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1086
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1088
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic8 _ _ _ fact1913 fact1918 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp23)))

private theorem fact1920 : ¬(TopologyByExample.UltraconnectedSpace (sp23)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact73
    («conditional_rule.wedge-ultraconnected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic141 _ _ _ _ fact1913 fact1916 fact1920 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp23)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  have _h3724 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1922
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(TotallyDisconnectedSpace (sp58)) :=
  have _h3729 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1924
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(TotallySeparatedSpace (sp58)) :=
  have _h3734 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1926
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : ¬(ZeroDimensionalSpace (sp58)) :=
  have _h3739 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1928
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic23 _ _ Shared00.fact1059 («conditional_rule.open-extension-scattered» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1930
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : ¬(DiscreteTopology (sp58)) :=
  have _h3748 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : ¬(DiscreteTopology (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1932
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  have _h3753 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1934
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  have _h3758 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact715 fact1936
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact188 fact1103
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(CompactSpace (sp23)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ParacompactSpace (sp58) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ParacompactSpace (sp23) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact715 Shared01.fact221 fact1940
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCantorChain :=
    TopologyByExample.UltrafilterCantorChain.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCantorChain) :=
    TopologyByExample.UltrafilterCantorChain.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(CompactSpace TopologyByExample.UltrafilterCantorChain) :=
    TopologyByExample.UltrafilterCantorChain.not_compactSpace

private theorem fact1945 : ¬(Finite TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1944 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : T1Space TopologyByExample.UltrafilterCantorChain :=
  propLogic202 _ _ _ _ fact1942 fact1943 fact1945 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (h1 := h1) (h3 := h3))

private theorem condition1947 : Nonempty TopologyByExample.UltrafilterCantorChain := by
  have h3775 : Nonempty TopologyByExample.UltrafilterCantorChain := inferInstance
  exact h3775

private theorem fact1948 : TopologyByExample.HasClosedPoint
    TopologyByExample.UltrafilterCantorChain :=
  have _h3776 : Nonempty TopologyByExample.UltrafilterCantorChain := condition1947
  propLogic3 _ _ fact1946 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : T0Space TopologyByExample.UltrafilterCantorChain :=
  propLogic189 _ _ _ fact1942 fact1945 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : T0Space (sp13) :=
  propLogic203 _ _ _ fact1948 fact1948 fact1949 fact1949 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : T1Space (sp13) :=
  propLogic203 _ _ _ fact1948 fact1948 fact1946 fact1946 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ParacompactSpace TopologyByExample.UltrafilterCantorChain :=
    TopologyByExample.UltrafilterCantorChain.paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCantorChain :=
    TopologyByExample.UltrafilterCantorChain.stronglyConnectedSpace

private theorem fact1954 : TopologyByExample.MetacompactSpace
    TopologyByExample.UltrafilterCantorChain :=
  propLogic3 _ _ fact1952 (fun _ ↦ «conditional_rule.paracompact-implies-metacompact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

private theorem fact1955 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic10 _ _ _ fact1954 fact1944 (fun _ _ ↦
    «conditional_rule.ultraconnected-metacompact-implies-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : ¬(NormalSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic8 _ _ _ fact1953 fact1955 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : ¬(T2Space TopologyByExample.UltrafilterCantorChain) :=
  propLogic27 _ _ _ fact1952 fact1956 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : ¬(T2Space (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1957 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : ¬(T25Space TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1957 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : ¬(T25Space (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1959 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact1961 : ¬(Subsingleton TopologyByExample.UltrafilterCantorChain) :=
  have _h3800 : Nonempty TopologyByExample.UltrafilterCantorChain := condition1947
  propLogic1 _ _ fact1943 (fun _ ↦
    «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic12 _ _ _ fact1953 fact1961 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact1962 («conditional_rule.wedge-functionally-hausdorff» (X
    := (TopologyByExample.UltrafilterCantorChain)) (Y :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(RegularSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic27 _ _ _ fact1952 fact1956 (fun _ _ ↦
    «conditional_rule.paracompact-regular-implies-normal» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(RegularSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1964 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact1966 : TopologyByExample.PseudocompactSpace
    TopologyByExample.UltrafilterCantorChain :=
  propLogic3 _ _ fact1953 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact1967 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.UltrafilterCantorChain :=
  propLogic3 _ _ fact1952 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact1968 : ¬(CountablyCompactSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic7 _ _ _ fact1952 fact1944 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : ¬(CompletelyRegularSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic140 _ _ _ _ fact1966 fact1967 fact1968 (fun _ _ _ ↦
    «conditional_rule.pseudocompact-countably-paracompact-countably-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact1969 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(NormalSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1956 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(CompletelyNormalSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic0 _ _ fact1956 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(CompletelyNormalSpace (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact1972 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(PerfectlyNormalSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1972 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1974 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : PreconnectedSpace TopologyByExample.UltrafilterCantorChain :=
  propLogic3 _ _ fact1953 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : PreconnectedSpace (sp13) :=
  propLogic207 _ _ _ fact1948 fact1948 fact1976 fact1976 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCantorChain :=
  propLogic36 _ _ _ fact1946 fact1942 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic2 _ _ _ fact1978 fact1961 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(TopologyByExample.PathPreconnectedSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1979 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic12 _ _ _ fact1942 fact1961 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(TopologyByExample.ArcConnectedSpace (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact1981 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact1983 : ¬(PreirreducibleSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic27 _ _ _ fact1967 fact1968 (fun _ _ ↦
    «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : ¬(LocallyConnectedSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic143 _ _ _ _ fact1946 fact1942 fact1983 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(LocallyConnectedSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1984 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(LocallyPathConnectedSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1984 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(LocallyPathConnectedSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1986 («conditional_rule.wedge-locally-path-connected» (X
    := (TopologyByExample.UltrafilterCantorChain)) (Y :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(DiscreteTopology TopologyByExample.UltrafilterCantorChain) :=
  propLogic66 _ _ _ fact1976 fact1961 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic9 _ _ _ fact1942 fact1988 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1990 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1989 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.UltrafilterCantorChain)) (Y :=
    (TopologyByExample.UltrafilterCantorChain)))

private theorem condition1991 : Nontrivial TopologyByExample.UltrafilterCantorChain := by
  have h3859 : Nontrivial TopologyByExample.UltrafilterCantorChain := inferInstance
  exact h3859

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  have _h3860 : Nontrivial TopologyByExample.UltrafilterCantorChain := condition1991
  propLogic208 _ _ _ _ fact1948 fact1948 fact1976 fact1976 fact1943
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic1 _ _ fact1992 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : TopologyByExample.StronglyConnectedSpace (sp13) :=
  propLogic203 _ _ _ fact1948 fact1948 fact1953 fact1953
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.UltrafilterCantorChain))
    (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : TopologyByExample.TotallyPathDisconnectedSpace (sp13) :=
  propLogic203 _ _ _ fact1948 fact1948 fact1978 fact1978
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(TotallyDisconnectedSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic9 _ _ _ fact1976 fact1961 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1997 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1996 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.UltrafilterCantorChain)) (Y :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : ¬(TotallySeparatedSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1996 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1999 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact1998 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact2000 : ¬(IndiscreteTopology TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1944 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(ZeroDimensionalSpace TopologyByExample.UltrafilterCantorChain) :=
  propLogic9 _ _ _ fact1976 fact2000 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2002 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact2001 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2003 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic258 _ _ _ _ fact1942 fact1943 fact1945 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-finite» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2004 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact2003 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(DiscreteTopology (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact1988 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

private theorem fact2006 : ¬(TopologyByExample.SubmetrizableSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic1 _ _ fact1962 (fun _ ↦ «conditional_rule.submetrizable-implies-functionally-hausdorff»
    (X := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic0 _ _ fact2006 (fun _ ↦ «conditional_rule.metrizable-implies-submetrizable» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic205 _ _ _ fact1948 fact1948 fact2007 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCantorChain) :=
  propLogic0 _ _ fact2007 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact2009 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.UltrafilterCantorChain)) (Y :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCantorChain :=
  propLogic3 _ _ fact1967 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic207 _ _ _ fact1948 fact1948 fact2011 fact2011
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2013 : ¬(CompactSpace (sp13)) :=
  propLogic206 _ _ _ fact1948 fact1948 fact1944 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.UltrafilterCantorChain)) (Y := (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2014 : ParacompactSpace (sp13) :=
  propLogic203 _ _ _ fact1948 fact1948 fact1952 fact1952 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.UltrafilterCantorChain)) (Y :=
    (TopologyByExample.UltrafilterCantorChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : T0Space (sp65) :=
  propLogic137 _ _ _ Shared03.fact784 Shared02.fact1182 («conditional_rule.sum-t0» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2016 : T1Space (sp65) :=
  propLogic137 _ _ _ Shared03.fact760 Shared02.fact1181 («conditional_rule.sum-t1» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(T2Space (sp65)) :=
  propLogic93 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(T25Space (sp65)) :=
  propLogic93 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X := (ℚ)) (Y
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(RegularSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact1175 («conditional_rule.sum-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(CompletelyRegularSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact1176 («conditional_rule.sum-completely-regular» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2022 : ¬(NormalSpace (sp65)) :=
  propLogic93 _ _ _ fact613 («conditional_rule.sum-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic93 _ _ _ fact1701 («conditional_rule.sum-completely-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic93 _ _ _ fact1704 («conditional_rule.sum-perfectly-normal» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(PreconnectedSpace (sp65)) :=
  have _h3927 : Nonempty ℚ := condition1759
  have _h3928 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologyByExample.PathPreconnectedSpace (sp65)) :=
  have _h3931 : Nonempty ℚ := condition1759
  have _h3932 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2027 : ¬(TopologyByExample.ArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact2026 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2028 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact794 («conditional_rule.sum-locally-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2029 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact791 («conditional_rule.sum-locally-path-connected» (X := (ℚ)) (Y
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact790 («conditional_rule.sum-locally-arc-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2031 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  propLogic0 _ _ fact2025 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact2031 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h3947 : Nonempty ℚ := condition1759
  have _h3948 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : TopologyByExample.TotallyPathDisconnectedSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact1059 Shared02.fact1184
    («conditional_rule.sum-totally-path-disconnected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : TotallyDisconnectedSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact786 Shared02.fact1183
    («conditional_rule.sum-totally-disconnected» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic93 _ _ _ Shared02.fact1185 («conditional_rule.sum-totally-separated» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : ¬(ZeroDimensionalSpace (sp65)) :=
  propLogic93 _ _ _ fact630 («conditional_rule.sum-zero-dimensional» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact804 («conditional_rule.sum-scattered» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : ¬(DiscreteTopology (sp65)) :=
  propLogic68 _ _ _ Shared03.fact789 («conditional_rule.sum-discrete» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic93 _ _ _ fact1736 («conditional_rule.sum-metrizable» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact1050 («conditional_rule.sum-completely-metrizable» (X := (ℚ)) (Y
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact1054 fact859 («conditional_rule.sum-countably-metacompact» (X :=
    (ℚ)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(CompactSpace (sp65)) :=
  propLogic68 _ _ _ Shared03.fact770 («conditional_rule.sum-compact» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ParacompactSpace TopologyByExample.TwoLimitSequence :=
  propLogic4 _ _ fact856 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ParacompactSpace (sp65) :=
  propLogic137 _ _ _ Shared03.fact778 fact2044 («conditional_rule.sum-paracompact» (X := (ℚ)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : T0Space (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact81 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : T1Space (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact67 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : T2Space (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact44 Shared03.fact370
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : T25Space (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared00.fact965 Shared00.fact1066
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : TopologyByExample.FunctionallyHausdorffSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared00.fact945 Shared00.fact1052
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : RegularSpace (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared03.fact820 Shared03.fact377
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : CompletelyRegularSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared03.fact819 Shared03.fact380
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : NormalSpace (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact216 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : CompletelyNormalSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact178 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : PerfectlyNormalSpace (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact218 Shared03.fact374
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : PreconnectedSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact182 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : TopologyByExample.PathPreconnectedSpace (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact181 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : TopologyByExample.ArcConnectedSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact78 Shared03.fact396
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(LocallyConnectedSpace (sp49)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared00.fact962
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic12 _ _ _ fact2047 fact2062 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic12 _ _ _ fact2047 fact2062 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared00.fact961
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared00.fact963
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact237
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact79
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(DiscreteTopology (sp49)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact191
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : TopologicalSpace.MetrizableSpace (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact217 Shared03.fact369
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : TopologicalSpace.IsCompletelyMetrizableSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact197 Shared03.fact368
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact188 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(CompactSpace (sp49)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : ParacompactSpace (sp49) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact373 Shared01.fact221 Shared03.fact394
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : TopologyByExample.HasClosedPoint TopologyByExample.TwoLimitSequence :=
  have _h4036 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic3 _ _ Shared02.fact1181 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(T0Space (sp42)) :=
  propLogic47 _ _ fact2076 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2078 : ¬(T1Space (sp42)) :=
  propLogic1 _ _ fact2077 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp42)))

private theorem fact2079 : WeaklyLocallyCompactSpace TopologyByExample.TwoLimitSequence :=
  propLogic4 _ _ fact856 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

private theorem fact2080 : WeaklyLocallyCompactSpace (sp42) :=
  propLogic45 _ _ _ fact2076 fact2079
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(RegularSpace (sp42)) :=
  propLogic46 _ _ _ fact2076 Shared02.fact1175 («conditional_rule.indiscrete-loop-blowup-regular»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(T2Space (sp42)) :=
  propLogic39 _ _ _ fact2080 fact2081 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(T25Space (sp42)) :=
  propLogic1 _ _ fact2082 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic0 _ _ fact2083 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2085 : ¬(CompletelyRegularSpace (sp42)) :=
  propLogic44 _ _ _ fact2076 Shared02.fact1176
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(NormalSpace (sp42)) :=
  propLogic46 _ _ _ fact2076 fact613 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2087 : ¬(CompletelyNormalSpace (sp42)) :=
  propLogic44 _ _ _ fact2076 fact1701 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(PerfectlyNormalSpace (sp42)) :=
  propLogic46 _ _ _ fact2076 fact1704 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(PreconnectedSpace (sp42)) :=
  propLogic44 _ _ _ fact2076 fact1715 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  propLogic46 _ _ _ fact2076 fact1718 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.TwoLimitSequence) :=
  propLogic8 _ _ _ Shared02.fact1180 fact1709 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic44 _ _ _ fact2076 fact2091 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(LocallyConnectedSpace (sp42)) :=
  propLogic46 _ _ _ fact2076 fact17 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(LocallyPathConnectedSpace (sp42)) :=
  propLogic46 _ _ _ fact2076 fact19
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic47 _ _ fact2076 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic24 _ _ fact2076 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact2096 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  propLogic47 _ _ fact2076 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  propLogic47 _ _ fact2076 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : ¬(TotallyDisconnectedSpace (sp42)) :=
  propLogic0 _ _ fact2099 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : ¬(TotallySeparatedSpace (sp42)) :=
  propLogic1 _ _ fact2082 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : ¬(ZeroDimensionalSpace (sp42)) :=
  propLogic47 _ _ fact2076 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  propLogic0 _ _ fact2077 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : ¬(DiscreteTopology (sp42)) :=
  propLogic0 _ _ fact2093 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  propLogic0 _ _ fact2081 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  propLogic0 _ _ fact2105 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic43 _ _ _ fact2076 fact859
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : CompactSpace (sp42) :=
  propLogic43 _ _ _ fact2076 fact856 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : ParacompactSpace (sp42) :=
  propLogic45 _ _ _ fact2076 fact2044 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : T0Space (sp56) :=
  propLogic105 _ _ Shared02.fact1182 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : T0Space (sp21) :=
  propLogic138 _ _ _ Shared02.fact1182 fact2110 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2112 : T1Space (sp56) :=
  propLogic105 _ _ Shared02.fact1181 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : T1Space (sp21) :=
  propLogic138 _ _ _ Shared02.fact1181 fact2112 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(T2Space (sp21)) :=
  propLogic100 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(T25Space (sp21)) :=
  propLogic100 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(RegularSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact1175 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact1176 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2119 : ¬(NormalSpace (sp21)) :=
  propLogic100 _ _ _ fact613 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(CompletelyNormalSpace (sp21)) :=
  propLogic100 _ _ _ fact1701 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2121 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic100 _ _ _ fact1704 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

private theorem condition2122 : Nonempty (sp56) := by
  have h4129 : Nonempty (sp56) := inferInstance
  exact h4129

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(PreconnectedSpace (sp21)) :=
  have _h4128 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  have _h4130 : Nonempty (sp56) := condition2122
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.TwoLimitSequence))
    (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TopologyByExample.PathPreconnectedSpace (sp21)) :=
  have _h4133 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  have _h4134 : Nonempty (sp56) := condition2122
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic0 _ _ fact2124 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(LocallyConnectedSpace (sp21)) :=
  propLogic100 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(LocallyPathConnectedSpace (sp21)) :=
  propLogic100 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic100 _ _ _ fact21 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  propLogic0 _ _ fact2123 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : TopologyByExample.PathPreconnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  have _h4153 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.TwoLimitSequence)))

private theorem fact2132 : ¬(Subsingleton (sp56)) :=
  propLogic1 _ _ fact2131 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic48 _ _ _ fact2130 fact2132 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic97 _ _ _ fact2133 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic12 _ _ _ fact2113 fact2134 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  have _h4160 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  have _h4161 : Nonempty (sp56) := condition2122
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : PreconnectedSpace (sp56) :=
  propLogic3 _ _ fact2130 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic32 _ _ fact1736 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(DiscreteTopology (sp56)) :=
  propLogic0 _ _ fact2138 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic9 _ _ _ fact2137 fact2139 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic97 _ _ _ fact2140 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2142 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic100 _ _ _ Shared02.fact1185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic100 _ _ _ fact630 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  have _h4179 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic97 _ _ _ fact2144 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : ¬(DiscreteTopology (sp21)) :=
  propLogic100 _ _ _ fact16 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic100 _ _ _ fact1736 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic100 _ _ _ fact1739 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic105 _ _ fact859 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic138 _ _ _ fact859 fact2149 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : CompactSpace (sp56) :=
  have _h4194 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic4 _ _ fact856 (fun _ ↦ «conditional_rule.uniform-cone-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : CompactSpace (sp21) :=
  propLogic138 _ _ _ fact856 fact2151 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : ParacompactSpace (sp56) :=
  propLogic14 _ _ fact2044 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ParacompactSpace (sp21) :=
  propLogic138 _ _ _ fact2044 fact2153 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)) (Y := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : ¬(T0Space (sp20)) :=
  propLogic47 _ _ fact895 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(T1Space (sp20)) :=
  propLogic1 _ _ fact2155 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : CompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic26 _ _ fact856 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

private theorem fact2158 : WeaklyLocallyCompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic4 _ _ fact2157 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

private theorem fact2159 : WeaklyLocallyCompactSpace (sp20) :=
  propLogic45 _ _ _ fact895 fact2158
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(RegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic62 _ _ Shared02.fact1175 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(RegularSpace (sp20)) :=
  propLogic46 _ _ _ fact895 fact2160 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(T2Space (sp20)) :=
  propLogic39 _ _ _ fact2159 fact2161 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(T25Space (sp20)) :=
  propLogic1 _ _ fact2162 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic0 _ _ fact2163 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic28 _ _ Shared02.fact1176 («conditional_rule.pathless-cone-completely-regular-reflection»
    (X := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic44 _ _ _ fact895 fact2165 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

private theorem fact2167 : R0Space (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic3 _ _ fact898 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic39 _ _ _ fact2167 fact2165 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : ¬(NormalSpace (sp20)) :=
  propLogic46 _ _ _ fact895 fact2168 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : ¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic28 _ _ fact1701 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic44 _ _ _ fact895 fact2170 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : ¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic28 _ _ fact1704 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic46 _ _ _ fact895 fact2172 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : PreconnectedSpace (sp20) :=
  propLogic43 _ _ _ fact895 fact911 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact895 fact917 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic44 _ _ _ fact895 fact919 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : ¬(LocallyConnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact895 fact914 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic46 _ _ _ fact895 fact922
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic47 _ _ fact895 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  propLogic24 _ _ fact895 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact2180 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2182 : ¬(TopologyByExample.StronglyConnectedSpace (sp20)) :=
  propLogic47 _ _ fact895 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2183 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic47 _ _ fact895 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic0 _ _ fact2183 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic1 _ _ fact2162 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic47 _ _ fact895 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic0 _ _ fact2155 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(DiscreteTopology (sp20)) :=
  propLogic0 _ _ fact2177 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic0 _ _ fact2161 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic0 _ _ fact2189 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic43 _ _ _ fact895 fact937
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : CompactSpace (sp20) :=
  propLogic43 _ _ _ fact895 fact2157 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ParacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic26 _ _ fact2044 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ParacompactSpace (sp20) :=
  propLogic45 _ _ _ fact895 fact2193 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : T0Space (sp27) :=
  propLogic184 _ _ _ _ _ fact1157 Shared01.fact18 fact1158 Shared01.fact29
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : T1Space (sp27) :=
  propLogic184 _ _ _ _ _ fact1157 Shared01.fact18 fact1155 Shared01.fact16
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(T2Space TopologyByExample.Telophase) :=
  propLogic10 _ _ _ fact1169 fact1173 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(T2Space (sp27)) :=
  propLogic186 _ _ _ _ _ fact1157 Shared01.fact18 fact2197 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.Telophase)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(T25Space TopologyByExample.Telophase) :=
  propLogic1 _ _ fact2197 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(T25Space (sp27)) :=
  propLogic186 _ _ _ _ _ fact1157 Shared01.fact18 fact2199 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.Telophase)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2199 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp27)) :=
  propLogic187 _ _ _ _ _ fact1157 Shared01.fact18 fact2201
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

private theorem fact2203 : ¬(TopologyByExample.SemiregularSpace TopologyByExample.Telophase) :=
    TopologyByExample.Telophase.not_semiregularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(RegularSpace TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2203 (fun _ ↦ «conditional_rule.regular-implies-semiregular» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(RegularSpace (sp27)) :=
  propLogic186 _ _ _ _ _ fact1157 Shared01.fact18 fact2204 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.Telophase)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(CompletelyRegularSpace TopologyByExample.Telophase) :=
  propLogic0 _ _ fact2204 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(CompletelyRegularSpace (sp27)) :=
  propLogic187 _ _ _ _ _ fact1157 Shared01.fact18 fact2206
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : ¬(NormalSpace TopologyByExample.Telophase) :=
  propLogic52 _ _ _ _ fact1170 fact1175 fact1173 (fun _ _ _ ↦
    «conditional_rule.normal-connected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(NormalSpace (sp27)) :=
  propLogic186 _ _ _ _ _ fact1157 Shared01.fact18 fact2208 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.Telophase)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(CompletelyNormalSpace (sp27)) :=
  propLogic192 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact5
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : ¬(PerfectlyNormalSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact19
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : PreconnectedSpace (sp27) :=
  propLogic185 _ _ _ _ _ fact1157 Shared01.fact18 fact1170 Shared01.fact10
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : TopologyByExample.PathPreconnectedSpace (sp27) :=
  propLogic184 _ _ _ _ _ fact1157 Shared01.fact18 fact1169 Shared01.fact9
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : ¬(TopologyByExample.ArcConnectedSpace (sp27)) :=
  propLogic187 _ _ _ _ _ fact1157 Shared01.fact18 fact1173 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.Telophase)) (Y := (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(LocallyConnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact14
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(LocallyPathConnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact21
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact22
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact31
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(TopologyByExample.BiconnectedSpace (sp27)) :=
  propLogic12 _ _ _ fact2196 fact2218 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(TopologyByExample.HasDispersionPoint (sp27)) :=
  propLogic12 _ _ _ fact2196 fact2218 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp27)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(TopologyByExample.StronglyConnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact28
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TotallyDisconnectedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact30
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TotallySeparatedSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact32
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(ZeroDimensionalSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact34
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(TopologyByExample.ScatteredSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact27
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(DiscreteTopology (sp27)) :=
  propLogic192 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact15
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologicalSpace.MetrizableSpace (sp27)) :=
  propLogic191 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact3
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp27)) :=
  propLogic192 _ _ _ _ _ fact1157 Shared01.fact18 Shared01.fact4
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : TopologyByExample.CountablyMetacompactSpace (sp27) :=
  propLogic185 _ _ _ _ _ fact1157 Shared01.fact18 fact1199 Shared01.fact13
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : CompactSpace (sp27) :=
  propLogic185 _ _ _ _ _ fact1157 Shared01.fact18 fact1196 Shared01.fact1
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ParacompactSpace TopologyByExample.Telophase :=
  propLogic4 _ _ fact1196 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ParacompactSpace (sp27) :=
  propLogic184 _ _ _ _ _ fact1157 Shared01.fact18 fact2231 Shared01.fact24
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Telophase)) (Y :=
    (TopologyByExample.AlexandroffSquare)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : TopologyByExample.HasClosedPoint (sp18) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(T0Space (sp1)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(T1Space (sp1)) :=
  propLogic1 _ _ fact2234 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact455 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic81 _ _ _ fact2233 fact2236 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic24 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(T2Space (sp1)) :=
  propLogic10 _ _ _ fact2237 fact2238 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(T25Space (sp1)) :=
  propLogic1 _ _ fact2239 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic0 _ _ fact2240 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : RegularSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared02.fact506 Shared03.fact377
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : RegularSpace (sp1) :=
  propLogic81 _ _ _ fact2233 fact2242 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : CompletelyRegularSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared02.fact488 Shared03.fact380
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : CompletelyRegularSpace (sp1) :=
  propLogic61 _ _ _ fact2233 fact2244 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : NormalSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact468 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : NormalSpace (sp1) :=
  propLogic81 _ _ _ fact2233 fact2246 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : CompletelyNormalSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact429 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : CompletelyNormalSpace (sp1) :=
  propLogic61 _ _ _ fact2233 fact2248 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic84 _ _ _ fact2233 fact2250 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : PreconnectedSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact437 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : PreconnectedSpace (sp1) :=
  propLogic61 _ _ _ fact2233 fact2252 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(LocallyConnectedSpace (sp1)) :=
  propLogic84 _ _ _ fact2233 fact2254 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic84 _ _ _ fact2233 fact2256
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  propLogic24 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact2259 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(TopologyByExample.StronglyConnectedSpace (sp1)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic0 _ _ fact2262 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic1 _ _ fact2239 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic47 _ _ fact2233 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic0 _ _ fact2234 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(DiscreteTopology (sp1)) :=
  propLogic0 _ _ fact2255 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic0 _ _ fact2251 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic0 _ _ fact2268 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact445 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : TopologyByExample.CountablyMetacompactSpace (sp1) :=
  propLogic61 _ _ _ fact2233 fact2270
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : CompactSpace (sp18) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared03.fact442 Shared03.fact378
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : CompactSpace (sp1) :=
  propLogic61 _ _ _ fact2233 fact2272 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ParacompactSpace (sp18) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact373 Shared02.fact504 Shared03.fact394
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ParacompactSpace (sp1) :=
  propLogic81 _ _ _ fact2233 fact2274 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(T0Space (sp51)) :=
  propLogic47 _ _ Shared03.fact373 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(T1Space (sp51)) :=
  propLogic1 _ _ fact2276 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(TopologyByExample.ArcConnectedSpace (sp51)) :=
  propLogic24 _ _ Shared03.fact373 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(T2Space (sp51)) :=
  propLogic10 _ _ _ Shared03.fact398 fact2278 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(T25Space (sp51)) :=
  propLogic1 _ _ fact2279 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  propLogic0 _ _ fact2280 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : PerfectlyNormalSpace (sp51) :=
  propLogic45 _ _ _ Shared03.fact373 Shared03.fact374
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic46 _ _ _ Shared03.fact373 Shared02.fact896
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic47 _ _ Shared03.fact373
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic24 _ _ Shared03.fact373 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact2285 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  propLogic47 _ _ Shared03.fact373
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic47 _ _ Shared03.fact373
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2289 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic0 _ _ fact2288 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic1 _ _ fact2279 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(ZeroDimensionalSpace (sp51)) :=
  propLogic47 _ _ Shared03.fact373 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  propLogic0 _ _ fact2276 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(DiscreteTopology (sp51)) :=
  propLogic0 _ _ Shared03.fact391 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic0 _ _ fact2279 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic0 _ _ fact2294 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : CompactSpace (sp51) :=
  propLogic43 _ _ _ Shared03.fact373 Shared03.fact378
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.WarsawCircle)))

private theorem fact2297 : TopologyByExample.HasClosedPoint (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(T0Space (sp22)) :=
  propLogic47 _ _ fact2297 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(T1Space (sp22)) :=
  propLogic1 _ _ fact2298 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp22)))

private theorem fact2300 : WeaklyLocallyCompactSpace (sp56) :=
  propLogic105 _ _ fact856 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

private theorem fact2301 : WeaklyLocallyCompactSpace (sp22) :=
  propLogic45 _ _ _ fact2297 fact2300
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : ¬(RegularSpace (sp56)) :=
  propLogic32 _ _ Shared02.fact1175 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(RegularSpace (sp22)) :=
  propLogic46 _ _ _ fact2297 fact2302 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(T2Space (sp22)) :=
  propLogic39 _ _ _ fact2301 fact2303 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(T25Space (sp22)) :=
  propLogic1 _ _ fact2304 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic0 _ _ fact2305 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic107 _ _ Shared02.fact1176 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic44 _ _ _ fact2297 fact2307 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : ¬(NormalSpace (sp56)) :=
  propLogic32 _ _ fact613 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(NormalSpace (sp22)) :=
  propLogic46 _ _ _ fact2297 fact2309 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic32 _ _ fact1701 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic44 _ _ _ fact2297 fact2311 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic13 _ _ fact1704 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic46 _ _ _ fact2297 fact2313 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : PreconnectedSpace (sp22) :=
  propLogic43 _ _ _ fact2297 fact2137 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic45 _ _ _ fact2297 fact2130 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : TopologyByExample.ArcConnectedSpace (sp56) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : TopologyByExample.ArcConnectedSpace (sp22) :=
  propLogic43 _ _ _ fact2297 fact2317 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(LocallyConnectedSpace (sp56)) :=
  propLogic32 _ _ fact17 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic46 _ _ _ fact2297 fact2319 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic32 _ _ fact19 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic46 _ _ _ fact2297 fact2321
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic47 _ _ fact2297 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic24 _ _ fact2297 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact2324 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic47 _ _ fact2297 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic47 _ _ fact2297 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic0 _ _ fact2327 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic1 _ _ fact2304 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic47 _ _ fact2297 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic0 _ _ fact2298 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(DiscreteTopology (sp22)) :=
  propLogic0 _ _ fact2320 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic0 _ _ fact2303 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic0 _ _ fact2333 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : TopologyByExample.CountablyMetacompactSpace (sp22) :=
  propLogic43 _ _ _ fact2297 fact2149
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : CompactSpace (sp22) :=
  propLogic43 _ _ _ fact2297 fact2151 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ParacompactSpace (sp22) :=
  propLogic45 _ _ _ fact2297 fact2153 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(T2Space (sp56)) :=
  propLogic32 _ _ Shared02.fact1177 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(T25Space (sp56)) :=
  propLogic107 _ _ Shared02.fact1178 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic107 _ _ Shared02.fact1179 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact2321 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2342 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact2131 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h4576 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic1 _ _ fact2338 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(ZeroDimensionalSpace (sp56)) :=
  have _h4581 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic32 _ _ fact1739 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(T0Space (sp24)) :=
  propLogic47 _ _ Shared01.fact715 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(T1Space (sp24)) :=
  propLogic1 _ _ fact2347 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp24)))

private theorem fact2349 : WeaklyLocallyCompactSpace (sp58) :=
  propLogic25 _ («conditional_rule.open-extension-weakly-locally-compact» (X :=
    (TopologyByExample.WarsawCircle)))

private theorem fact2350 : WeaklyLocallyCompactSpace (sp24) :=
  propLogic45 _ _ _ Shared01.fact715 fact2349
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : ¬(RegularSpace (sp24)) :=
  propLogic46 _ _ _ Shared01.fact715 fact1075 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : ¬(T2Space (sp24)) :=
  propLogic39 _ _ _ fact2350 fact2351 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : ¬(T25Space (sp24)) :=
  propLogic1 _ _ fact2352 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic0 _ _ fact2353 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic44 _ _ _ Shared01.fact715 fact1077
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : NormalSpace (sp24) :=
  propLogic45 _ _ _ Shared01.fact715 Shared01.fact723
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : CompletelyNormalSpace (sp24) :=
  propLogic43 _ _ _ Shared01.fact715 Shared01.fact713
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic46 _ _ _ Shared01.fact715 fact1910
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : PreconnectedSpace (sp24) :=
  propLogic43 _ _ _ Shared01.fact715 Shared01.fact714
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : TopologyByExample.PathPreconnectedSpace (sp24) :=
  propLogic45 _ _ _ Shared01.fact715 Shared01.fact724
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : TopologyByExample.ArcConnectedSpace (sp24) :=
  propLogic43 _ _ _ Shared01.fact715 Shared01.fact708
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(LocallyConnectedSpace (sp24)) :=
  propLogic46 _ _ _ Shared01.fact715 Shared01.fact722
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic46 _ _ _ Shared01.fact715 fact1086
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic47 _ _ Shared01.fact715
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  propLogic24 _ _ Shared01.fact715 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact2365 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  propLogic47 _ _ Shared01.fact715
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic47 _ _ Shared01.fact715
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic0 _ _ fact2368 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp24)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15
