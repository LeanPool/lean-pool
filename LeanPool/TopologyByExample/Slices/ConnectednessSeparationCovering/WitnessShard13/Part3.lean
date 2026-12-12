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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RealsContinuumPower
public import LeanPool.TopologyByExample.Spaces.RefinedErdosInfinity
public import LeanPool.TopologyByExample.Spaces.ReverseNatExtensionBernstein
public import LeanPool.TopologyByExample.Spaces.ReverseNatExtensionCantor
public import LeanPool.TopologyByExample.Spaces.ReverseNatExtensionOmegaOne
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RoyLattice
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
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
import LeanPool.TopologyByExample.Theorems.CardinalitySpaceCoverage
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
import LeanPool.TopologyByExample.Theorems.HereditarilyConnectedDispersion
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
import LeanPool.TopologyByExample.Theorems.RealRayArcs
import LeanPool.TopologyByExample.Theorems.Realcompact
public import LeanPool.TopologyByExample.Theorems.RightOrderSourceRepresentatives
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard13.Part2

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(RegularSpace (sp47)) :=
  propLogic32 _ _ Shared00.fact1000 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic107 _ _ Shared00.fact1001 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : ¬(NormalSpace (sp47)) :=
  propLogic32 _ _ Shared00.fact997 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic32 _ _ Shared00.fact998 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic13 _ _ Shared00.fact1010 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : TopologyByExample.PathPreconnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : PreconnectedSpace (sp47) :=
  propLogic3 _ _ fact2190 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2192 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(LocallyConnectedSpace (sp47)) :=
  propLogic32 _ _ fact15 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic32 _ _ fact17 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic0 _ _ fact2194 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  have _h4856 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact2196 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h4861 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.RoyLattice.Space)))

private theorem fact2199 : ¬(Subsingleton (sp47)) :=
  propLogic1 _ _ fact2196 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic48 _ _ _ fact2190 fact2199 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic32 _ _ Shared00.fact1008 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact2201 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic9 _ _ _ fact2191 fact2202 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact2184 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(ZeroDimensionalSpace (sp47)) :=
  have _h4876 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  have _h4879 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic32 _ _ Shared00.fact991
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic105 _ _ Shared00.fact1004 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(CompactSpace (sp47)) :=
  propLogic32 _ _ fact1690 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(ParacompactSpace (sp47)) :=
  propLogic13 _ _ Shared00.fact1009 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : T0Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact741 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : T1Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact735 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : T2Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact734 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : T25Space (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact274 Shared00.fact993
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : ¬(RegularSpace (sp20)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact118 Shared00.fact1000
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : ¬(CompletelyRegularSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : ¬(NormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact727 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : ¬(CompletelyNormalSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(PerfectlyNormalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : PreconnectedSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact261 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologyByExample.PathPreconnectedSpace (sp20)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 fact118 fact131 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologyByExample.ArcConnectedSpace (sp20)) :=
  propLogic71 _ _ _ _ _ Shared03.fact737 fact118 fact130 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : ¬(LocallyConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(LocallyPathConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologyByExample.BiconnectedSpace (sp20)) :=
  have _h4922 : Nontrivial TopologyByExample.RoyLattice.Space := condition137
  propLogic69 _ _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact261 Shared00.fact1002
    Shared01.fact267 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(TopologyByExample.HasDispersionPoint (sp20)) :=
  propLogic1 _ _ fact2227 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp20)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : TopologyByExample.StronglyConnectedSpace (sp20) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 fact118 Shared03.fact720 Shared00.fact1006
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TotallyDisconnectedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(TotallySeparatedSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(ZeroDimensionalSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(TopologyByExample.ScatteredSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(DiscreteTopology (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(TopologicalSpace.MetrizableSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : TopologyByExample.CountablyMetacompactSpace (sp20) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact262 Shared00.fact1004
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(CompactSpace (sp20)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(ParacompactSpace (sp20)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 fact118 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : T0Space (sp33) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1003 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2242 : ¬(T1Space (sp33)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1004 («conditional_rule.wedge-t1»
    (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(T2Space (sp33)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1005 («conditional_rule.wedge-t2»
    (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : ¬(T25Space (sp33)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1027
    («conditional_rule.wedge-urysohn» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1007
    («conditional_rule.wedge-functionally-hausdorff» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : ¬(RegularSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1000
    («conditional_rule.wedge-regular» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : ¬(CompletelyRegularSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1001
    («conditional_rule.wedge-completely-regular» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : ¬(NormalSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact997
    («conditional_rule.wedge-normal» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : ¬(CompletelyNormalSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact998
    («conditional_rule.wedge-completely-normal» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : ¬(PerfectlyNormalSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1010
    («conditional_rule.wedge-perfectly-normal» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : PreconnectedSpace (sp33) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1020 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : ¬(TopologyByExample.PathPreconnectedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 fact131 («conditional_rule.wedge-path-connected»
    (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(TopologyByExample.ArcConnectedSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 fact130 («conditional_rule.wedge-arc-connected»
    (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(LocallyConnectedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 fact15
    («conditional_rule.wedge-locally-connected» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : ¬(LocallyPathConnectedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 fact17
    («conditional_rule.wedge-locally-path-connected» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 fact19
    («conditional_rule.wedge-locally-arc-connected» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : TopologyByExample.HasDispersionPoint (sp33) :=
  propLogic201 _ _ _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1038 Shared00.fact1011
    Shared01.fact1022 Shared00.fact986 («conditional_rule.wedge-dispersion-ultra-t1» (X := (Prop))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : TopologyByExample.BiconnectedSpace (sp33) :=
  propLogic3 _ _ fact2257 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp33)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : TopologyByExample.StronglyConnectedSpace (sp33) :=
  propLogic123 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1034 Shared00.fact1006
    («conditional_rule.wedge-strongly-connected» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp33)) :=
  propLogic124 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1036
    («conditional_rule.wedge-totally-path-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2261 : ¬(TotallyDisconnectedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1013
    («conditional_rule.wedge-totally-disconnected» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(TotallySeparatedSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1015
    («conditional_rule.wedge-totally-separated» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(ZeroDimensionalSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1016
    («conditional_rule.wedge-zero-dimensional» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TopologyByExample.ScatteredSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact990
    («conditional_rule.wedge-scattered» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2265 : ¬(DiscreteTopology (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1005
    («conditional_rule.wedge-discrete» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2266 : ¬(TopologicalSpace.MetrizableSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1008
    («conditional_rule.wedge-metrizable» (X := (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2267 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact991
    («conditional_rule.wedge-completely-metrizable» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2268 : TopologyByExample.CountablyMetacompactSpace (sp33) :=
  propLogic121 _ _ _ _ _ Shared01.fact1029 fact118 Shared01.fact1025 Shared00.fact1004
    («conditional_rule.wedge-countably-metacompact» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2269 : ¬(CompactSpace (sp33)) :=
  propLogic122 _ _ _ _ _ Shared01.fact1029 fact118 fact1690 («conditional_rule.wedge-compact» (X :=
    (Prop)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2270 : ¬(ParacompactSpace (sp33)) :=
  propLogic125 _ _ _ _ _ Shared01.fact1029 fact118 Shared00.fact1009
    («conditional_rule.wedge-paracompact» (X := (Prop)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2271 : T0Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact806 fact1704
    («conditional_rule.wedge-t0» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2272 : T1Space (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact767 fact1696
    («conditional_rule.wedge-t1» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2273 : ¬(T2Space (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact807 («conditional_rule.wedge-t2» (X
    := (OnePoint ℚ)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2274 : ¬(T25Space (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact772
    («conditional_rule.wedge-urysohn» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2275 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact773
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2276 : ¬(RegularSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact801
    («conditional_rule.wedge-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2277 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact764
    («conditional_rule.wedge-completely-regular» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2278 : ¬(NormalSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact762
    («conditional_rule.wedge-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2279 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact763
    («conditional_rule.wedge-completely-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2280 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact799
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2281 : PreconnectedSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact766 fact1720
    («conditional_rule.wedge-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2282 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact798
    («conditional_rule.wedge-path-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2283 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact753
    («conditional_rule.wedge-arc-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2284 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact795
    («conditional_rule.wedge-locally-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2285 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact792
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2286 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact793
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2287 : TopologyByExample.HasDispersionPoint (sp25) :=
  propLogic198 _ _ _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact767 fact1696 Shared03.fact787
    fact1699 («conditional_rule.wedge-dispersion-t1-t1» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2288 : TopologyByExample.BiconnectedSpace (sp25) :=
  propLogic3 _ _ fact2287 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

private theorem fact2289 : ¬(TopologyByExample.PseudocompactSpace
    TopologyByExample.RefinedErdosInfinity) :=
    TopologyByExample.RefinedErdosInfinity.not_pseudocompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2290 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic1 _ _ fact2289 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2291 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1698 fact2290
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2292 : TopologyByExample.TotallyPathDisconnectedSpace (sp25) :=
  propLogic123 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact809 fact1730
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2293 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact808
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2294 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact810
    («conditional_rule.wedge-totally-separated» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2295 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact811
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2296 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact805
    («conditional_rule.wedge-scattered» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2297 : ¬(DiscreteTopology (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact771
    («conditional_rule.wedge-discrete» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2298 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic124 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact756
    («conditional_rule.wedge-metrizable» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2299 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic150 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact757
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

private theorem fact2300 : TopologyByExample.MetacompactSpace
    TopologyByExample.RefinedErdosInfinity := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2301 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.RefinedErdosInfinity :=
  propLogic3 _ _ fact2300 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2302 : TopologyByExample.CountablyMetacompactSpace (sp25) :=
  propLogic121 _ _ _ _ _ Shared03.fact776 fact1698 Shared03.fact769 fact2301
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint ℚ)) (Y :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2303 : ¬(CompactSpace (sp25)) :=
  propLogic122 _ _ _ _ _ Shared03.fact776 fact1698 fact1702 («conditional_rule.wedge-compact» (X :=
    (OnePoint ℚ)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2304 : ¬(ParacompactSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic39 _ _ _ fact1695 fact1716 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2305 : ¬(ParacompactSpace (sp25)) :=
  propLogic125 _ _ _ _ _ Shared03.fact776 fact1698 fact2304 («conditional_rule.wedge-paracompact»
    (X := (OnePoint ℚ)) (Y := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2306 : T0Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact570 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2307 : T1Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact551 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2308 : T2Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact548 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2309 : T25Space (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact573 Shared00.fact993
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2310 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact1007
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2311 : ¬(RegularSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact1000
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2312 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact1001
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2313 : ¬(NormalSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact997 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2314 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic71 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact998
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2315 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact1010
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2316 : PreconnectedSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact554 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2317 : ¬(TopologyByExample.PathPreconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact565
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2318 : ¬(TopologyByExample.ArcConnectedSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact540
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2319 : ¬(LocallyConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact537
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2320 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact562
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2321 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact563
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2322 : TopologyByExample.HasDispersionPoint (sp18) :=
  propLogic210 _ _ _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact551 Shared00.fact1011
    Shared00.fact535 Shared00.fact986 («conditional_rule.wedge-dispersion-t1-t1» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2323 : TopologyByExample.BiconnectedSpace (sp18) :=
  propLogic3 _ _ fact2322 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2324 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact569
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2325 : TopologyByExample.TotallyPathDisconnectedSpace (sp18) :=
  propLogic72 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact550 Shared00.fact1014
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.KnasterKuratowskiFan)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2326 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact571
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2327 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact572
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2328 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact575
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y
    := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2329 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic73 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact568
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2330 : ¬(DiscreteTopology (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact538
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2331 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact1008
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2332 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact543
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2333 : TopologyByExample.CountablyMetacompactSpace (sp18) :=
  propLogic70 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact556 Shared00.fact1004
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KnasterKuratowskiFan))
    (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2334 : ¬(CompactSpace (sp18)) :=
  propLogic114 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact542
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2335 : ¬(ParacompactSpace (sp18)) :=
  propLogic74 _ _ _ _ _ Shared00.fact561 fact118 Shared00.fact1009
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KnasterKuratowskiFan)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2336 : ¬(CompletelyNormalSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact1716 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2337 : ¬(PerfectlyNormalSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic1 _ _ fact2336 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2338 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic11 _ _ _ fact1700 fact2290 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2339 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact2338 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2340 : ¬(LocallyConnectedSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic11 _ _ _ fact1700 fact2290 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2341 : ¬(LocallyPathConnectedSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic1 _ _ fact2340 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

private theorem fact2342 : SecondCountableTopology TopologyByExample.RefinedErdosInfinity :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2343 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic12 _ _ _ fact2342 fact1701 (fun _ _ ↦
    «conditional_rule.scattered-second-countable-implies-sigma-compact» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2344 : ¬(DiscreteTopology TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact2343 (fun _ ↦ «conditional_rule.discrete-implies-scattered» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2345 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic9 _ _ _ fact1700 fact2344 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2346 : ¬(TotallyDisconnectedSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic9 _ _ _ fact1720 fact2344 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2347 : ¬(TotallySeparatedSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic1 _ _ fact2346 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2348 : ¬(ZeroDimensionalSpace TopologyByExample.RefinedErdosInfinity) :=
  propLogic1 _ _ fact1713 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2349 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact1711 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2350 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.RefinedErdosInfinity) :=
  propLogic0 _ _ fact2349 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.RefinedErdosInfinity)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2351 : T0Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact839 Shared00.fact1012
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2352 : T1Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact799 Shared00.fact1011
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2353 : T2Space (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact798 Shared00.fact994
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2354 : ¬(T25Space (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact483 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2355 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2356 : ¬(RegularSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact807 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2357 : ¬(CompletelyRegularSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2358 : ¬(NormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact809 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2359 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2360 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2361 : PreconnectedSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact820 Shared00.fact1002
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2362 : ¬(TopologyByExample.PathPreconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2363 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2364 : ¬(LocallyConnectedSpace (sp23)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 fact118 fact15 («conditional_rule.wedge-locally-connected»
    (X := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2365 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2366 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2367 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  have _h5197 : Nontrivial TopologyByExample.RoyLattice.Space := condition137
  propLogic69 _ _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact820 Shared00.fact1002
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2368 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact2367 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2369 : TopologyByExample.StronglyConnectedSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact494 Shared00.fact1006
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2370 : TopologyByExample.TotallyPathDisconnectedSpace (sp23) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact800 Shared00.fact1014
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2371 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2372 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2373 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2374 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2375 : ¬(DiscreteTopology (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2376 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2377 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2378 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact481 Shared00.fact1004
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2379 : ¬(CompactSpace (sp23)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2380 : ¬(ParacompactSpace (sp23)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 fact118 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2381 : T0Space (sp39) :=
  propLogic133 _ _ Shared00.fact1012 Shared00.fact1012 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2382 : T1Space (sp39) :=
  propLogic133 _ _ Shared00.fact1011 Shared00.fact1011 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2383 : T2Space (sp39) :=
  propLogic133 _ _ Shared00.fact994 Shared00.fact994 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2384 : T25Space (sp39) :=
  propLogic133 _ _ Shared00.fact993 Shared00.fact993 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2385 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  have _h5234 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5235 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1007 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2386 : ¬(RegularSpace (sp39)) :=
  have _h5238 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5239 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1000 («conditional_rule.product-regular» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2387 : ¬(CompletelyRegularSpace (sp39)) :=
  have _h5242 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5243 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1001 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2388 : ¬(NormalSpace (sp39)) :=
  have _h5246 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic28 _ _ Shared00.fact997 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2389 : ¬(CompletelyNormalSpace (sp39)) :=
  have _h5249 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic28 _ _ Shared00.fact998 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2390 : ¬(PerfectlyNormalSpace (sp39)) :=
  have _h5252 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic28 _ _ Shared00.fact1010 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2391 : PreconnectedSpace (sp39) :=
  propLogic133 _ _ Shared00.fact1002 Shared00.fact1002 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2392 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h5257 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5258 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ fact131 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2393 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact2392 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2394 : ¬(LocallyConnectedSpace (sp39)) :=
  have _h5263 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5264 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ fact15 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2395 : ¬(LocallyPathConnectedSpace (sp39)) :=
  have _h5267 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5268 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ fact17 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2396 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact2395 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2397 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic132 _ _ Shared00.fact996 Shared00.fact996
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2398 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact2397 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2399 : TopologyByExample.StronglyConnectedSpace (sp39) :=
  propLogic133 _ _ Shared00.fact1006 Shared00.fact1006 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2400 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic133 _ _ Shared00.fact1014 Shared00.fact1014 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2401 : ¬(TotallyDisconnectedSpace (sp39)) :=
  have _h5281 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5282 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1013 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2402 : ¬(TotallySeparatedSpace (sp39)) :=
  have _h5285 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5286 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1015 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2403 : ¬(ZeroDimensionalSpace (sp39)) :=
  have _h5289 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5290 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1016 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2404 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  have _h5293 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5294 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact990 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2405 : ¬(DiscreteTopology (sp39)) :=
  have _h5297 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic28 _ _ Shared00.fact1005 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2406 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  have _h5300 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5301 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact1008 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2407 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  have _h5304 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5305 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ Shared00.fact991 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

private theorem fact2408 : Countable (sp39) :=
  propLogic133 _ _ Shared00.fact988 Shared00.fact988 (fun _ _ ↦
    «conditional_rule.product-countable.forward» (X := (TopologyByExample.RoyLattice.Space)) (Y :=
    (TopologyByExample.RoyLattice.Space)))

private theorem fact2409 : TopologyByExample.MetacompactSpace (sp39) :=
  propLogic6 _ _ _ fact2408 fact2382 (fun _ _ ↦ «conditional_rule.countable-t1-implies-metacompact»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2410 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic3 _ _ fact2409 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2411 : ¬(CompactSpace (sp39)) :=
  have _h5314 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  have _h5315 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic179 _ _ fact1690 («conditional_rule.product-compact» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2412 : ¬(ParacompactSpace (sp39)) :=
  have _h5318 : Nonempty TopologyByExample.RoyLattice.Space := condition11
  propLogic28 _ _ Shared00.fact1009 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.RoyLattice.Space)) (Y := (TopologyByExample.RoyLattice.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2413 : T0Space (sp76) :=
  propLogic138 _ _ _ Shared03.fact941 Shared01.fact81 («conditional_rule.sum-t0» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2414 : T1Space (sp76) :=
  propLogic138 _ _ _ Shared00.fact657 Shared01.fact67 («conditional_rule.sum-t1» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2415 : T2Space (sp76) :=
  propLogic138 _ _ _ Shared01.fact890 Shared01.fact44 («conditional_rule.sum-t2» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2416 : T25Space (sp76) :=
  propLogic138 _ _ _ Shared00.fact666 Shared00.fact965 («conditional_rule.sum-urysohn» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2417 : TopologyByExample.FunctionallyHausdorffSpace (sp76) :=
  propLogic138 _ _ _ Shared00.fact636 Shared00.fact945
    («conditional_rule.sum-functionally-hausdorff» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2418 : RegularSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact506 Shared03.fact820 («conditional_rule.sum-regular» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2419 : CompletelyRegularSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact488 Shared03.fact819 («conditional_rule.sum-completely-regular»
    (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2420 : NormalSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact468 Shared01.fact216 («conditional_rule.sum-normal» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2421 : CompletelyNormalSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact429 Shared01.fact178 («conditional_rule.sum-completely-normal» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2422 : ¬(PerfectlyNormalSpace (sp76)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2423 : ¬(PreconnectedSpace (sp76)) :=
  have _h5341 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5342 : Nonempty ℝ := condition1082
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2424 : ¬(TopologyByExample.PathPreconnectedSpace (sp76)) :=
  have _h5345 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5346 : Nonempty ℝ := condition1082
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2425 : ¬(TopologyByExample.ArcConnectedSpace (sp76)) :=
  propLogic0 _ _ fact2424 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2426 : LocallyConnectedSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact417 Shared01.fact207 («conditional_rule.sum-locally-connected» (X
    := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2427 : ¬(LocallyPathConnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2428 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2429 : ¬(TopologyByExample.BiconnectedSpace (sp76)) :=
  propLogic0 _ _ fact2423 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2430 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2431 : ¬(TopologyByExample.HasDispersionPoint (sp76)) :=
  propLogic12 _ _ _ fact2414 fact2430 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp76)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2432 : ¬(TopologyByExample.StronglyConnectedSpace (sp76)) :=
  have _h5363 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5364 : Nonempty ℝ := condition1082
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2433 : ¬(TotallyDisconnectedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2434 : ¬(TotallySeparatedSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2435 : ¬(ZeroDimensionalSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2436 : ¬(TopologyByExample.ScatteredSpace (sp76)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2437 : ¬(DiscreteTopology (sp76)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2438 : ¬(TopologicalSpace.MetrizableSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2439 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp76)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2440 : TopologyByExample.CountablyMetacompactSpace (sp76) :=
  propLogic138 _ _ _ Shared03.fact445 Shared01.fact188
    («conditional_rule.sum-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2441 : ¬(CompactSpace (sp76)) :=
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2442 : ParacompactSpace (sp76) :=
  propLogic138 _ _ _ Shared02.fact504 Shared01.fact221 («conditional_rule.sum-paracompact» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2443 : ¬(T0Space (sp26)) :=
  propLogic47 _ _ Shared01.fact886 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2444 : ¬(T1Space (sp26)) :=
  propLogic1 _ _ fact2443 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2445 : TopologyByExample.PathPreconnectedSpace (sp26) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact893
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2446 : ¬(TopologyByExample.ArcConnectedSpace (sp26)) :=
  propLogic24 _ _ Shared01.fact886 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2447 : ¬(T2Space (sp26)) :=
  propLogic10 _ _ _ fact2445 fact2446 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2448 : ¬(T25Space (sp26)) :=
  propLogic1 _ _ fact2447 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2449 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp26)) :=
  propLogic0 _ _ fact2448 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2450 : RegularSpace (sp26) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact895
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2451 : CompletelyRegularSpace (sp26) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact883
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2452 : NormalSpace (sp26) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact892
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2453 : ¬(CompletelyNormalSpace (sp26)) :=
  propLogic120 _ _ _ Shared01.fact886 Shared01.fact882
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2454 : ¬(PerfectlyNormalSpace (sp26)) :=
  propLogic84 _ _ _ Shared01.fact886 Shared01.fact894
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2455 : PreconnectedSpace (sp26) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact884
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2456 : LocallyConnectedSpace (sp26) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact887
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2457 : ¬(LocallyPathConnectedSpace (sp26)) :=
  propLogic84 _ _ _ Shared01.fact886 Shared01.fact888
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2458 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp26)) :=
  propLogic47 _ _ Shared01.fact886
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2459 : ¬(TopologyByExample.BiconnectedSpace (sp26)) :=
  propLogic24 _ _ Shared01.fact886 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2460 : ¬(TopologyByExample.HasDispersionPoint (sp26)) :=
  propLogic1 _ _ fact2459 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2461 : ¬(TopologyByExample.StronglyConnectedSpace (sp26)) :=
  propLogic47 _ _ Shared01.fact886
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2462 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp26)) :=
  propLogic47 _ _ Shared01.fact886
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2463 : ¬(TotallyDisconnectedSpace (sp26)) :=
  propLogic0 _ _ fact2462 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2464 : ¬(TotallySeparatedSpace (sp26)) :=
  propLogic1 _ _ fact2447 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2465 : ¬(ZeroDimensionalSpace (sp26)) :=
  propLogic47 _ _ Shared01.fact886 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2466 : ¬(TopologyByExample.ScatteredSpace (sp26)) :=
  propLogic0 _ _ fact2443 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2467 : ¬(DiscreteTopology (sp26)) :=
  propLogic0 _ _ fact2465 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2468 : ¬(TopologicalSpace.MetrizableSpace (sp26)) :=
  propLogic0 _ _ fact2454 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2469 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp26)) :=
  propLogic8 _ _ _ fact2456 fact2457 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp26)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2470 : TopologyByExample.CountablyMetacompactSpace (sp26) :=
  propLogic61 _ _ _ Shared01.fact886 Shared01.fact885
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2471 : ¬(CompactSpace (sp26)) :=
  propLogic120 _ _ _ Shared01.fact886 Shared01.fact880
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2472 : ParacompactSpace (sp26) :=
  propLogic81 _ _ _ Shared01.fact886 Shared01.fact889
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2473 : ¬(T0Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact508
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2474 : ¬(T1Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact511
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2475 : ¬(T2Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact495
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2476 : ¬(T25Space (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact496
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2477 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact497
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2478 : RegularSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared03.fact820 Shared02.fact507
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2479 : CompletelyRegularSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared03.fact819 Shared02.fact489
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2480 : NormalSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact216 Shared02.fact503
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2481 : CompletelyNormalSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact178 Shared02.fact487
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2482 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact501
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2483 : PreconnectedSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact182 Shared02.fact490
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2484 : TopologyByExample.PathPreconnectedSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact181 Shared02.fact494
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2485 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact482
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2486 : LocallyConnectedSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact207 Shared02.fact484
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2487 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact485
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2488 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact500
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2489 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact510
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2490 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic8 _ _ _ fact2484 fact2489 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2491 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic8 _ _ _ fact2486 fact2487 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2492 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact512
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2493 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact513
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2494 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact514
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2495 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact492
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2496 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact509
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2497 : ¬(DiscreteTopology (sp12)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact493
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2498 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact502
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2499 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared02.fact486
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2500 : TopologyByExample.CountablyMetacompactSpace (sp12) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact188 Shared02.fact491
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2501 : ¬(CompactSpace (sp12)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2502 : ParacompactSpace (sp12) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared02.fact498 Shared01.fact221 Shared02.fact505
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2503 : T0Space (sp75) :=
  propLogic5 _ _ _ Shared03.fact941 Shared01.fact81 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2504 : T1Space (sp75) :=
  propLogic5 _ _ _ Shared00.fact657 Shared01.fact67 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2505 : T25Space (sp75) :=
  propLogic5 _ _ _ Shared00.fact666 Shared00.fact965 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2506 : TopologyByExample.FunctionallyHausdorffSpace (sp75) :=
  propLogic5 _ _ _ Shared00.fact636 Shared00.fact945 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2507 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic0 _ _ Shared01.fact888 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2508 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic167 _ _ _ Shared00.fact656 Shared01.fact46
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2509 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic1 _ _ fact2508 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2510 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  have _h5521 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5522 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact655 («conditional_rule.product-strongly-connected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2511 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  have _h5525 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5526 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.product-totally-path-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2512 : ¬(TotallyDisconnectedSpace (sp75)) :=
  have _h5529 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5530 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.product-totally-disconnected» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2513 : ¬(TotallySeparatedSpace (sp75)) :=
  have _h5533 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5534 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.product-totally-separated» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2514 : ¬(ZeroDimensionalSpace (sp75)) :=
  have _h5537 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5538 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.product-zero-dimensional» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2515 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  have _h5541 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5542 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.product-scattered» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2516 : ¬(DiscreteTopology (sp75)) :=
  have _h5545 : Nonempty ℝ := condition1082
  propLogic28 _ _ Shared00.fact632 («conditional_rule.product-discrete-first-factor» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2517 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  have _h5548 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5549 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.product-metrizable» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2518 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  have _h5552 : Nonempty (OnePoint TopologyByExample.OpenLongRay) := condition418
  have _h5553 : Nonempty ℝ := condition1082
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.product-completely-metrizable» (X :=
    (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2519 : T0Space (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact81 Shared03.fact942
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2520 : ¬(T1Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact943
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2521 : ¬(T2Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact944
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2522 : ¬(T25Space (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact948
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2523 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact921
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2524 : ¬(RegularSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact932
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2525 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact916
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2526 : NormalSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact216 Shared03.fact928
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2527 : CompletelyNormalSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact178 Shared03.fact915
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2528 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact931
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2529 : PreconnectedSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact182 Shared03.fact917
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2530 : TopologyByExample.PathPreconnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact181 Shared03.fact930
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2531 : TopologyByExample.ArcConnectedSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact78 Shared03.fact911
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2532 : LocallyConnectedSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact207 Shared03.fact925
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2533 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact926
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2534 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact924
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2535 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic149 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2536 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic8 _ _ _ fact2530 fact2535 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2537 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic8 _ _ _ fact2532 fact2533 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2538 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact946
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2539 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact945
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2540 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact947
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2541 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact949
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2542 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact938
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2543 : ¬(DiscreteTopology (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact920
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2544 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact927
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2545 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared03.fact914
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2546 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact188 Shared03.fact919
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2547 : ¬(CompactSpace (sp17)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2548 : ParacompactSpace (sp17) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared03.fact922 Shared01.fact221 Shared03.fact929
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2549 : ¬(T0Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact342
    («conditional_rule.wedge-t0» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2550 : ¬(T1Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact343
    («conditional_rule.wedge-t1» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2551 : ¬(T2Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact344
    («conditional_rule.wedge-t2» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2552 : ¬(T25Space (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact345
    («conditional_rule.wedge-urysohn» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2553 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact346
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2554 : RegularSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared03.fact820 Shared01.fact360
    («conditional_rule.wedge-regular» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2555 : CompletelyRegularSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared03.fact819 Shared01.fact329
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2556 : NormalSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact216 Shared01.fact354
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2557 : CompletelyNormalSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact178 Shared01.fact327
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2558 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact351
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2559 : PreconnectedSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact182 Shared01.fact335
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2560 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact181 Shared01.fact358
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2561 : TopologyByExample.ArcConnectedSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact78 Shared01.fact315
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2562 : LocallyConnectedSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact207 Shared01.fact320
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2563 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact322
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2564 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact348
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2565 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact362
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2566 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic8 _ _ _ fact2560 fact2565 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2567 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic8 _ _ _ fact2562 fact2563 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2568 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact363
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2569 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact364
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2570 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact365
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2571 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact340
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2572 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact361
    («conditional_rule.wedge-scattered» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2573 : ¬(DiscreteTopology (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact341
    («conditional_rule.wedge-discrete» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2574 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact352
    («conditional_rule.wedge-metrizable» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2575 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact323
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2576 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact188 Shared01.fact339
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y :=
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2577 : ¬(CompactSpace (sp11)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2578 : ParacompactSpace (sp11) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 Shared01.fact347 Shared01.fact221 Shared01.fact356
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2579 : T0Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact941 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2580 : T1Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact657 Shared01.fact67
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2581 : T2Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared01.fact890 Shared01.fact44
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2582 : T25Space (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact666 Shared00.fact965
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2583 : TopologyByExample.FunctionallyHausdorffSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact636 Shared00.fact945
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2584 : RegularSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared02.fact506 Shared03.fact820
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2585 : CompletelyRegularSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared02.fact488 Shared03.fact819
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2586 : NormalSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact468 Shared01.fact216
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2587 : CompletelyNormalSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact429 Shared01.fact178
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2588 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact464
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2589 : PreconnectedSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact437 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2590 : TopologyByExample.PathPreconnectedSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact455 Shared01.fact181
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2591 : TopologyByExample.ArcConnectedSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact454 Shared01.fact78
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2592 : LocallyConnectedSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact417 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2593 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2594 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2595 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  have _h5708 : Nontrivial (OnePoint TopologyByExample.OpenLongRay) := condition607
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact437 Shared01.fact182
    Shared00.fact948 («conditional_rule.wedge-not-biconnected-right» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2596 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact2595 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2597 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2598 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2599 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2600 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2601 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2602 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2603 : ¬(DiscreteTopology (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2604 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2605 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2606 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared03.fact445 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2607 : ¬(CompactSpace (sp32)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2608 : ParacompactSpace (sp32) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact68 Shared02.fact504 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2609 : ¬(T0Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact981 («conditional_rule.wedge-t0» (X := (ℝ)) (Y
    := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2610 : ¬(T1Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact983 («conditional_rule.wedge-t1» (X := (ℝ)) (Y
    := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2611 : ¬(T2Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact987 («conditional_rule.wedge-t2» (X := (ℝ)) (Y
    := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2612 : ¬(T25Space (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact989 («conditional_rule.wedge-urysohn» (X :=
    (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2613 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact980 fact991
    («conditional_rule.wedge-functionally-hausdorff» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2614 : ¬(RegularSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact986 («conditional_rule.wedge-regular» (X :=
    (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2615 : ¬(CompletelyRegularSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact980 fact994
    («conditional_rule.wedge-completely-regular» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2616 : NormalSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact216 fact996
    («conditional_rule.wedge-normal» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2617 : CompletelyNormalSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact178 fact998
    («conditional_rule.wedge-completely-normal» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2618 : ¬(PerfectlyNormalSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1001
    («conditional_rule.wedge-perfectly-normal» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2619 : PreconnectedSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact182 fact1003
    («conditional_rule.wedge-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2620 : TopologyByExample.PathPreconnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact181 fact1005
    («conditional_rule.wedge-path-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2621 : TopologyByExample.ArcConnectedSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact78 fact1007
    («conditional_rule.wedge-arc-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2622 : LocallyConnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact207 fact1010
    («conditional_rule.wedge-locally-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2623 : LocallyPathConnectedSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact206 fact1012
    («conditional_rule.wedge-locally-path-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2624 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1014
    («conditional_rule.wedge-locally-arc-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2625 : ¬(TopologyByExample.StronglyConnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1020
    («conditional_rule.wedge-strongly-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2626 : ¬(TopologyByExample.BiconnectedSpace (sp13)) :=
  propLogic8 _ _ _ fact2620 fact2625 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2627 : ¬(TopologyByExample.HasDispersionPoint (sp13)) :=
  propLogic8 _ _ _ fact2622 fact2625 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp13)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2628 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1022
    («conditional_rule.wedge-totally-path-disconnected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2629 : ¬(TotallyDisconnectedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1024
    («conditional_rule.wedge-totally-disconnected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2630 : ¬(TotallySeparatedSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1026
    («conditional_rule.wedge-totally-separated» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2631 : ¬(ZeroDimensionalSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1028
    («conditional_rule.wedge-zero-dimensional» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2632 : ¬(TopologyByExample.ScatteredSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1030 («conditional_rule.wedge-scattered» (X :=
    (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2633 : ¬(DiscreteTopology (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact980 fact1032 («conditional_rule.wedge-discrete» (X :=
    (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2634 : ¬(TopologicalSpace.MetrizableSpace (sp13)) :=
  propLogic112 _ _ _ _ _ Shared01.fact68 fact980 fact1034 («conditional_rule.wedge-metrizable» (X
    := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2635 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp13)) :=
  propLogic173 _ _ _ _ _ Shared01.fact68 fact980 fact1036
    («conditional_rule.wedge-completely-metrizable» (X := (ℝ)) (Y := (sp40)))

private theorem fact2636 : CountablyCompactSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic4 _ _ fact215 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

private theorem fact2637 : TopologyByExample.CountablyParacompactSpace (Topology.WithUpper (Icc (0
    : ℝ) 1)) :=
  propLogic4 _ _ fact2636 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))))

private theorem fact2638 : TopologyByExample.CountablyMetacompactSpace (Topology.WithUpper (Icc (0
    : ℝ) 1)) :=
  propLogic3 _ _ fact2637 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2639 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic61 _ _ _ fact218 fact2638
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2640 : TopologyByExample.CountablyMetacompactSpace (sp13) :=
  propLogic109 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact188 fact2639
    («conditional_rule.wedge-countably-metacompact» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2641 : ¬(CompactSpace (sp13)) :=
  propLogic111 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (ℝ)) (Y := (sp40)))

private theorem fact2642 : ParacompactSpace (Topology.WithUpper (Icc (0 : ℝ) 1)) :=
  propLogic4 _ _ fact215 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2643 : ParacompactSpace (sp40) :=
  propLogic81 _ _ _ fact218 fact2642 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2644 : ParacompactSpace (sp13) :=
  propLogic113 _ _ _ _ _ Shared01.fact68 fact980 Shared01.fact221 fact2643
    («conditional_rule.wedge-paracompact» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2645 : T0Space (sp43) :=
  propLogic138 _ _ _ fact216 Shared03.fact38 («conditional_rule.sum-t0» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2646 : ¬(T1Space (sp43)) :=
  propLogic100 _ _ _ fact308 («conditional_rule.sum-t1» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2647 : ¬(T2Space (sp43)) :=
  propLogic100 _ _ _ fact312 («conditional_rule.sum-t2» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2648 : ¬(T25Space (sp43)) :=
  propLogic100 _ _ _ fact315 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2649 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic100 _ _ _ fact319 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2650 : ¬(RegularSpace (sp43)) :=
  propLogic100 _ _ _ fact322 («conditional_rule.sum-regular» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2651 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic100 _ _ _ fact325 («conditional_rule.sum-completely-regular» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2652 : NormalSpace (sp43) :=
  propLogic138 _ _ _ fact329 Shared03.fact17 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2653 : CompletelyNormalSpace (sp43) :=
  propLogic138 _ _ _ fact328 Shared03.fact14 («conditional_rule.sum-completely-normal» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2654 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic100 _ _ _ fact1000 («conditional_rule.sum-perfectly-normal» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

private theorem condition2655 : Nonempty TopologyByExample.Butterfly := by
  have h5830 : Nonempty TopologyByExample.Butterfly := inferInstance
  exact h5830

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2656 : ¬(PreconnectedSpace (sp43)) :=
  have _h5829 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  have _h5831 : Nonempty TopologyByExample.Butterfly := condition2655
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2657 : ¬(TopologyByExample.PathPreconnectedSpace (sp43)) :=
  have _h5834 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  have _h5835 : Nonempty TopologyByExample.Butterfly := condition2655
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2658 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic0 _ _ fact2657 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2659 : LocallyConnectedSpace (sp43) :=
  propLogic138 _ _ _ fact1009 Shared03.fact33 («conditional_rule.sum-locally-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2660 : LocallyPathConnectedSpace (sp43) :=
  propLogic138 _ _ _ fact262 Shared03.fact32 («conditional_rule.sum-locally-path-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2661 : TopologyByExample.LocallyArcConnectedSpace (sp43) :=
  propLogic138 _ _ _ fact261 Shared03.fact2 («conditional_rule.sum-locally-arc-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2662 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic0 _ _ fact2656 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2663 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic8 _ _ _ fact2659 fact2657 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2664 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  have _h5850 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  have _h5851 : Nonempty TopologyByExample.Butterfly := condition2655
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper (Icc (0 :
    ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2665 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact40 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2666 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact39 («conditional_rule.sum-totally-disconnected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2667 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact41 («conditional_rule.sum-totally-separated» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2668 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact42 («conditional_rule.sum-zero-dimensional» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2669 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact35 («conditional_rule.sum-scattered» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2670 : ¬(DiscreteTopology (sp43)) :=
  propLogic97 _ _ _ Shared03.fact5 («conditional_rule.sum-discrete» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2671 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact10 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2672 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact11 («conditional_rule.sum-completely-metrizable» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2673 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic138 _ _ _ fact2638 Shared03.fact22 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2674 : ¬(CompactSpace (sp43)) :=
  propLogic97 _ _ _ Shared03.fact7 («conditional_rule.sum-compact» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2675 : ParacompactSpace (sp43) :=
  propLogic138 _ _ _ fact2642 Shared03.fact34 («conditional_rule.sum-paracompact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (TopologyByExample.Butterfly)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2676 : T0Space ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact81 Shared01.fact81 («conditional_rule.sum-t0» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2677 : T1Space ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact67 Shared01.fact67 («conditional_rule.sum-t1» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2678 : T2Space ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact44 Shared01.fact44 («conditional_rule.sum-t2» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2679 : T25Space ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared00.fact965 Shared00.fact965 («conditional_rule.sum-urysohn» (X := (ℝ)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2680 : TopologyByExample.FunctionallyHausdorffSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared00.fact945 Shared00.fact945 («conditional_rule.sum-functionally-hausdorff»
    (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2681 : RegularSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared03.fact820 Shared03.fact820 («conditional_rule.sum-regular» (X := (ℝ)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2682 : CompletelyRegularSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared03.fact819 Shared03.fact819 («conditional_rule.sum-completely-regular» (X
    := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2683 : NormalSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact216 Shared01.fact216 («conditional_rule.sum-normal» (X := (ℝ)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2684 : CompletelyNormalSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact178 Shared01.fact178 («conditional_rule.sum-completely-normal» (X
    := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2685 : PerfectlyNormalSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact218 Shared01.fact218 («conditional_rule.sum-perfectly-normal» (X :=
    (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2686 : ¬(PreconnectedSpace ((ℝ) ⊕ (ℝ))) :=
  have _h5896 : Nonempty ℝ := condition1082
  have _h5897 : Nonempty ℝ := condition1082
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2687 : ¬(TopologyByExample.PathPreconnectedSpace ((ℝ) ⊕ (ℝ))) :=
  have _h5900 : Nonempty ℝ := condition1082
  have _h5901 : Nonempty ℝ := condition1082
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2688 : ¬(TopologyByExample.ArcConnectedSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic0 _ _ fact2687 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    ((ℝ) ⊕ (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2689 : LocallyConnectedSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact207 Shared01.fact207 («conditional_rule.sum-locally-connected» (X
    := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2690 : LocallyPathConnectedSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact206 Shared01.fact206 («conditional_rule.sum-locally-path-connected»
    (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2691 : TopologyByExample.LocallyArcConnectedSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared00.fact954 Shared00.fact954 («conditional_rule.sum-locally-arc-connected»
    (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2692 : ¬(TopologyByExample.BiconnectedSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic0 _ _ fact2686 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := ((ℝ) ⊕
    (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2693 : ¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared00.fact962 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2694 : ¬(TopologyByExample.HasDispersionPoint ((ℝ) ⊕ (ℝ))) :=
  propLogic12 _ _ _ fact2677 fact2693 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := ((ℝ) ⊕ (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2695 : ¬(TopologyByExample.StronglyConnectedSpace ((ℝ) ⊕ (ℝ))) :=
  have _h5918 : Nonempty ℝ := condition1082
  have _h5919 : Nonempty ℝ := condition1082
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2696 : ¬(TotallyDisconnectedSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared00.fact961 («conditional_rule.sum-totally-disconnected» (X := (ℝ)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2697 : ¬(TotallySeparatedSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared00.fact963 («conditional_rule.sum-totally-separated» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2698 : ¬(ZeroDimensionalSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared01.fact237 («conditional_rule.sum-zero-dimensional» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2699 : ¬(TopologyByExample.ScatteredSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared01.fact79 («conditional_rule.sum-scattered» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2700 : ¬(DiscreteTopology ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared01.fact191 («conditional_rule.sum-discrete» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2701 : TopologicalSpace.MetrizableSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact217 Shared01.fact217 («conditional_rule.sum-metrizable» (X := (ℝ))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2702 : TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact197 Shared01.fact197 («conditional_rule.sum-completely-metrizable»
    (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2703 : TopologyByExample.CountablyMetacompactSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact188 Shared01.fact188 («conditional_rule.sum-countably-metacompact»
    (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2704 : ¬(CompactSpace ((ℝ) ⊕ (ℝ))) :=
  propLogic179 _ _ Shared01.fact37 («conditional_rule.sum-compact» (X := (ℝ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2705 : ParacompactSpace ((ℝ) ⊕ (ℝ)) :=
  propLogic178 _ _ Shared01.fact221 Shared01.fact221 («conditional_rule.sum-paracompact» (X := (ℝ))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2706 : T0Space (sp73) :=
  propLogic178 _ _ Shared03.fact1082 Shared03.fact1082 («conditional_rule.sum-t0» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2707 : ¬(T1Space (sp73)) :=
  propLogic179 _ _ Shared03.fact1094 («conditional_rule.sum-t1» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2708 : ¬(T2Space (sp73)) :=
  propLogic179 _ _ Shared03.fact1095 («conditional_rule.sum-t2» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2709 : ¬(T25Space (sp73)) :=
  propLogic179 _ _ Shared03.fact1096 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper ℕ))
    (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2710 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp73)) :=
  propLogic179 _ _ Shared03.fact1081 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2711 : ¬(RegularSpace (sp73)) :=
  propLogic179 _ _ Shared03.fact1068 («conditional_rule.sum-regular» (X := (Topology.WithUpper ℕ))
    (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2712 : ¬(CompletelyRegularSpace (sp73)) :=
  propLogic179 _ _ Shared03.fact1069 («conditional_rule.sum-completely-regular» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2713 : NormalSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1084 Shared03.fact1084 («conditional_rule.sum-normal» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2714 : CompletelyNormalSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1066 Shared03.fact1066 («conditional_rule.sum-completely-normal» (X
    := (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2715 : ¬(PerfectlyNormalSpace (sp73)) :=
  propLogic179 _ _ Shared03.fact1092 («conditional_rule.sum-perfectly-normal» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2716 : ¬(PreconnectedSpace (sp73)) :=
  have _h5962 : Nonempty (Topology.WithUpper ℕ) := condition648
  have _h5963 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2717 : ¬(TopologyByExample.PathPreconnectedSpace (sp73)) :=
  have _h5966 : Nonempty (Topology.WithUpper ℕ) := condition648
  have _h5967 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2718 : ¬(TopologyByExample.ArcConnectedSpace (sp73)) :=
  propLogic0 _ _ fact2717 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2719 : LocallyConnectedSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1086 Shared03.fact1086 («conditional_rule.sum-locally-connected» (X
    := (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2720 : LocallyPathConnectedSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1085 Shared03.fact1085
    («conditional_rule.sum-locally-path-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2721 : ¬(TopologyByExample.LocallyArcConnectedSpace (Topology.WithUpper ℕ)) :=
  propLogic7 _ _ _ Shared03.fact1070 fact897 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2722 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp73)) :=
  propLogic179 _ _ fact2721 («conditional_rule.sum-locally-arc-connected» (X := (Topology.WithUpper
    ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2723 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic0 _ _ fact2716 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2724 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic8 _ _ _ fact2719 fact2717 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2725 : ¬(TopologyByExample.StronglyConnectedSpace (sp73)) :=
  have _h5984 : Nonempty (Topology.WithUpper ℕ) := condition648
  have _h5985 : Nonempty (Topology.WithUpper ℕ) := condition648
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2726 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp73)) :=
  propLogic179 _ _ Shared03.fact1093 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2727 : ¬(TotallyDisconnectedSpace (sp73)) :=
  propLogic179 _ _ fact661 («conditional_rule.sum-totally-disconnected» (X := (Topology.WithUpper
    ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2728 : ¬(TotallySeparatedSpace (Topology.WithUpper ℕ)) :=
  propLogic1 _ _ Shared03.fact1095 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2729 : ¬(TotallySeparatedSpace (sp73)) :=
  propLogic179 _ _ fact2728 («conditional_rule.sum-totally-separated» (X := (Topology.WithUpper ℕ))
    (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2730 : ¬(ZeroDimensionalSpace (Topology.WithUpper ℕ)) :=
  propLogic1 _ _ Shared03.fact1069 (fun _ ↦
    «conditional_rule.zero-dimensional-implies-completely-regular» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2731 : ¬(ZeroDimensionalSpace (sp73)) :=
  propLogic179 _ _ fact2730 («conditional_rule.sum-zero-dimensional» (X := (Topology.WithUpper ℕ))
    (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2732 : ¬(TopologyByExample.ScatteredSpace (sp73)) :=
  propLogic179 _ _ Shared03.fact1087 («conditional_rule.sum-scattered» (X := (Topology.WithUpper
    ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2733 : ¬(DiscreteTopology (sp73)) :=
  propLogic179 _ _ Shared03.fact1077 («conditional_rule.sum-discrete» (X := (Topology.WithUpper ℕ))
    (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2734 : ¬(TopologicalSpace.MetrizableSpace (Topology.WithUpper ℕ)) :=
  propLogic0 _ _ Shared03.fact1095 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2735 : ¬(TopologicalSpace.MetrizableSpace (sp73)) :=
  propLogic179 _ _ fact2734 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2736 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (Topology.WithUpper ℕ)) :=
  propLogic1 _ _ Shared03.fact1063 (fun _ ↦ «conditional_rule.completely-metrizable-implies-baire»
    (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2737 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp73)) :=
  propLogic179 _ _ fact2736 («conditional_rule.sum-completely-metrizable» (X := (Topology.WithUpper
    ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2738 : TopologyByExample.CountablyMetacompactSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1076 Shared03.fact1076
    («conditional_rule.sum-countably-metacompact» (X := (Topology.WithUpper ℕ)) (Y :=
    (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2739 : CompactSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1064 Shared03.fact1064 («conditional_rule.sum-compact» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2740 : ParacompactSpace (sp73) :=
  propLogic178 _ _ Shared03.fact1090 Shared03.fact1090 («conditional_rule.sum-paracompact» (X :=
    (Topology.WithUpper ℕ)) (Y := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2741 : CompactSpace (sp40) :=
  propLogic61 _ _ _ fact218 fact215 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2742 : ¬(T0Space (sp56)) :=
  propLogic68 _ _ _ Shared02.fact1151 («conditional_rule.sum-t0» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2743 : ¬(T1Space (sp56)) :=
  propLogic68 _ _ _ Shared02.fact1153 («conditional_rule.sum-t1» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2744 : ¬(T2Space (sp56)) :=
  propLogic68 _ _ _ Shared02.fact1155 («conditional_rule.sum-t2» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2745 : ¬(T25Space (sp56)) :=
  propLogic68 _ _ _ Shared02.fact1157 («conditional_rule.sum-urysohn» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2746 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact1140 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2747 : ¬(RegularSpace (sp56)) :=
  propLogic93 _ _ _ fact322 («conditional_rule.sum-regular» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2748 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic93 _ _ _ fact325 («conditional_rule.sum-completely-regular» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2749 : NormalSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact1147 fact329 («conditional_rule.sum-normal» (X := (WithTopology
    (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2750 : CompletelyNormalSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact1133 fact328 («conditional_rule.sum-completely-normal» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2751 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic93 _ _ _ fact1000 («conditional_rule.sum-perfectly-normal» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

private theorem condition2752 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h6041 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h6041
  have h6040 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h6041
    exact (inferInstance))
  exact h6040

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2753 : ¬(PreconnectedSpace (sp56)) :=
  have _h6042 : Nonempty (WithTopology (ℝ) ⊤) := condition2752
  have _h6043 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2754 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h6046 : Nonempty (WithTopology (ℝ) ⊤) := condition2752
  have _h6047 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2755 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact2754 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2756 : LocallyConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact1143 fact1009 («conditional_rule.sum-locally-connected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2757 : LocallyPathConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact874 fact262 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2758 : TopologyByExample.LocallyArcConnectedSpace (sp56) :=
  propLogic137 _ _ _ Shared02.fact873 fact261 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2759 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic0 _ _ fact2753 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2760 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic8 _ _ _ fact2756 fact2754 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2761 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h6062 : Nonempty (WithTopology (ℝ) ⊤) := condition2752
  have _h6063 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology (ℝ) ⊤)) (Y :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2762 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp56)) :=
  propLogic68 _ _ _ Shared02.fact878 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2763 : ¬(TotallyDisconnectedSpace (sp56)) :=
  propLogic68 _ _ _ Shared00.fact458 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2764 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic68 _ _ _ Shared00.fact460 («conditional_rule.sum-totally-separated» (X := (WithTopology
    (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2765 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic93 _ _ _ fact1351 («conditional_rule.sum-zero-dimensional» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2766 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic68 _ _ _ Shared00.fact455 («conditional_rule.sum-scattered» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2767 : ¬(DiscreteTopology (sp56)) :=
  propLogic68 _ _ _ Shared02.fact877 («conditional_rule.sum-discrete» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2768 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic68 _ _ _ Shared00.fact433 («conditional_rule.sum-metrizable» (X := (WithTopology (ℝ) ⊤))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2769 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic68 _ _ _ Shared00.fact434 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2770 : TopologyByExample.CountablyMetacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared00.fact442 fact2638 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2771 : CompactSpace (sp56) :=
  propLogic137 _ _ _ Shared00.fact428 fact215 («conditional_rule.sum-compact» (X := (WithTopology
    (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2772 : ParacompactSpace (sp56) :=
  propLogic137 _ _ _ Shared00.fact451 fact2642 («conditional_rule.sum-paracompact» (X :=
    (WithTopology (ℝ) ⊤)) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2773 : T0Space (sp38) :=
  propLogic178 _ _ fact216 fact216 («conditional_rule.sum-t0» (X := (Topology.WithUpper (Icc (0 :
    ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2774 : ¬(T1Space (sp38)) :=
  propLogic179 _ _ fact308 («conditional_rule.sum-t1» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2775 : ¬(T2Space (sp38)) :=
  propLogic179 _ _ fact312 («conditional_rule.sum-t2» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2776 : ¬(T25Space (sp38)) :=
  propLogic179 _ _ fact315 («conditional_rule.sum-urysohn» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2777 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic179 _ _ fact319 («conditional_rule.sum-functionally-hausdorff» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2778 : ¬(RegularSpace (sp38)) :=
  propLogic179 _ _ fact322 («conditional_rule.sum-regular» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2779 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic179 _ _ fact325 («conditional_rule.sum-completely-regular» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2780 : NormalSpace (sp38) :=
  propLogic178 _ _ fact329 fact329 («conditional_rule.sum-normal» (X := (Topology.WithUpper (Icc (0
    : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2781 : CompletelyNormalSpace (sp38) :=
  propLogic178 _ _ fact328 fact328 («conditional_rule.sum-completely-normal» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2782 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic179 _ _ fact1000 («conditional_rule.sum-perfectly-normal» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2783 : ¬(PreconnectedSpace (sp38)) :=
  have _h6108 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  have _h6109 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Topology.WithUpper (Icc (0 : ℝ) 1)))
    (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2784 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h6112 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  have _h6113 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2785 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact2784 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2786 : LocallyConnectedSpace (sp38) :=
  propLogic178 _ _ fact1009 fact1009 («conditional_rule.sum-locally-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2787 : LocallyPathConnectedSpace (sp38) :=
  propLogic178 _ _ fact262 fact262 («conditional_rule.sum-locally-path-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2788 : TopologyByExample.LocallyArcConnectedSpace (sp38) :=
  propLogic178 _ _ fact261 fact261 («conditional_rule.sum-locally-arc-connected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2789 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact2783 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2790 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic8 _ _ _ fact2786 fact2784 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2791 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h6128 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  have _h6129 : Nonempty (Topology.WithUpper (Icc (0 : ℝ) 1)) := condition217
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Topology.WithUpper (Icc (0 :
    ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2792 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic179 _ _ fact265 («conditional_rule.sum-totally-path-disconnected» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2793 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic179 _ _ fact1347 («conditional_rule.sum-totally-disconnected» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2794 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic179 _ _ fact1349 («conditional_rule.sum-totally-separated» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2795 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic179 _ _ fact1351 («conditional_rule.sum-zero-dimensional» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2796 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic179 _ _ fact263 («conditional_rule.sum-scattered» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2797 : ¬(DiscreteTopology (sp38)) :=
  propLogic179 _ _ fact264 («conditional_rule.sum-discrete» (X := (Topology.WithUpper (Icc (0 : ℝ)
    1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2798 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic179 _ _ fact1355 («conditional_rule.sum-metrizable» (X := (Topology.WithUpper (Icc (0 :
    ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2799 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic179 _ _ fact1357 («conditional_rule.sum-completely-metrizable» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2800 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic178 _ _ fact2638 fact2638 («conditional_rule.sum-countably-metacompact» (X :=
    (Topology.WithUpper (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2801 : CompactSpace (sp38) :=
  propLogic178 _ _ fact215 fact215 («conditional_rule.sum-compact» (X := (Topology.WithUpper (Icc
    (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2802 : ParacompactSpace (sp38) :=
  propLogic178 _ _ fact2642 fact2642 («conditional_rule.sum-paracompact» (X := (Topology.WithUpper
    (Icc (0 : ℝ) 1))) (Y := (Topology.WithUpper (Icc (0 : ℝ) 1))))

private theorem fact2803 : ¬(Finite (Topology.WithUpper ℕ)) :=
  propLogic38 _ _ _ Shared03.fact1082 Shared03.fact1087 (fun _ _ ↦
    «conditional_rule.finite-t0-implies-scattered» (X := (Topology.WithUpper ℕ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2804 : ¬(TopologyByExample.BiconnectedSpace (Topology.WithUpper ℕ)) :=
  propLogic175 _ _ _ _ Shared03.fact1094 Shared03.fact1088 fact2803 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X := (Topology.WithUpper
    ℕ)) (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2805 : T0Space (sp64) :=
  propLogic14 _ _ Shared03.fact606 («conditional_rule.open-extension-t0» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2806 : ¬(T1Space (sp64)) :=
  have _h6160 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2807 : ¬(T2Space (sp64)) :=
  have _h6163 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2808 : ¬(T25Space (sp64)) :=
  have _h6166 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2809 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  have _h6169 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2810 : ¬(RegularSpace (sp64)) :=
  have _h6172 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2811 : ¬(CompletelyRegularSpace (sp64)) :=
  have _h6175 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2812 : NormalSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2813 : CompletelyNormalSpace (sp64) :=
  propLogic14 _ _ Shared03.fact603 («conditional_rule.open-extension-completely-normal» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2814 : ¬(PerfectlyNormalSpace (sp64)) :=
  have _h6182 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-perfectly-normal» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2815 : PreconnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2816 : TopologyByExample.PathPreconnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-path-connected» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2817 : TopologyByExample.ScatteredSpace (sp64) :=
  propLogic14 _ _ Shared01.fact983 («conditional_rule.open-extension-scattered» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2818 : ¬(DiscreteTopology (sp64)) :=
  have _h6193 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-discrete» (X := (Topology.WithUpper ℕᵒᵈ)))

private theorem fact2819 : ¬(Subsingleton (sp64)) :=
  propLogic1 _ _ fact2818 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2820 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic8 _ _ _ fact2817 fact2819 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2821 : LocallyConnectedSpace (sp64) :=
  propLogic14 _ _ Shared03.fact629 («conditional_rule.open-extension-locally-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2822 : LocallyPathConnectedSpace (sp64) :=
  propLogic14 _ _ Shared03.fact628 («conditional_rule.open-extension-locally-path-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2823 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic129 _ _ _ fact1886 («conditional_rule.open-extension-locally-arc-connected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2824 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic182 _ _ _ Shared03.fact614 fact2044
    («conditional_rule.open-extension-biconnected-reflection» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2825 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic62 _ _ fact1797 («conditional_rule.open-extension-dispersion-point» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2826 : TopologyByExample.StronglyConnectedSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-strongly-connected» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2827 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp64)) :=
  have _h6210 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-totally-path-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2828 : ¬(TotallyDisconnectedSpace (sp64)) :=
  have _h6213 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-totally-disconnected» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2829 : ¬(TotallySeparatedSpace (sp64)) :=
  have _h6216 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-totally-separated» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2830 : ¬(ZeroDimensionalSpace (sp64)) :=
  have _h6219 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-zero-dimensional» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2831 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  have _h6222 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-metrizable» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2832 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  have _h6225 : Nonempty (Topology.WithUpper ℕᵒᵈ) := condition1425
  propLogic22 _ («conditional_rule.open-extension-not-completely-metrizable» (X :=
    (Topology.WithUpper ℕᵒᵈ)))

private theorem fact2833 : TopologyByExample.CountablyParacompactSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X := (Topology.WithUpper
    ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2834 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic3 _ _ fact2833 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2835 : CompactSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-compact» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2836 : ParacompactSpace (sp64) :=
  propLogic25 _ («conditional_rule.open-extension-paracompact» (X := (Topology.WithUpper ℕᵒᵈ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2837 : T0Space (sp78) :=
  (by
    let X := Fin 3
    exact (inferInstance))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2838 : TopologyByExample.BiconnectedSpace (sp78) :=
    TopologyByExample.three_point_chain_biconnected

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2839 : PreconnectedSpace (sp78) :=
  propLogic4 _ _ fact2838 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2840 : TopologyByExample.ScatteredSpace (sp78) :=
  have h6241 : WellFoundedGT (Fin 3) := inferInstance
  let : WellFoundedGT (Fin 3) := h6241
  (by
    let X := Fin 3
    let h_reverse_well_ordered := h6241
    exact (TopologyByExample.RightOrderTopologies.scatteredSpace))

private theorem fact2841 : ¬(Subsingleton (sp78)) :=
  have h6243 : Nontrivial (Fin 3) := inferInstance
  let : Nontrivial (Fin 3) := h6243
  (by
    let X := Fin 3
    let h_nontrivial := h6243
    exact (TopologyByExample.RightOrderTopologies.not_subsingleton))

private theorem fact2842 : TopologyByExample.HasIsolatedPoint (sp78) :=
  propLogic89 _ _ _ fact2840 fact2841 (fun _ h2 ↦
    «conditional_rule.scattered-no-isolated-point-implies-subsingleton» (X := (sp78)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2843 : ¬(T1Space (sp78)) :=
  propLogic106 _ _ _ _ fact2839 fact2842 fact2841 (fun _ _ _ ↦
    «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2844 : CompactSpace (sp78) :=
  have h6248 : ∃ x : (Fin 3), IsBot x := ⟨⊥, isBot_bot⟩
  (by
    let X := Fin 3
    let h_has_bot := h6248
    exact (TopologyByExample.RightOrderTopologies.compactSpace h_has_bot))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2845 : ¬(T2Space (sp78)) :=
  propLogic204 _ _ _ _ fact2844 fact2838 fact2841 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2846 : ¬(T25Space (sp78)) :=
  propLogic1 _ _ fact2845 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2847 : TopologyByExample.StronglyConnectedSpace (sp78) :=
  propLogic41 _ _ _ fact2838 fact2840 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2848 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp78)) :=
  propLogic12 _ _ _ fact2847 fact2841 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (sp78)))

private theorem fact2849 : TopologyByExample.HereditarilyConnectedSpace (sp78) :=
  (by
    let X := Fin 3
    exact (TopologyByExample.RightOrderTopologies.hereditarilyConnectedSpace))

private theorem fact2850 : PreirreducibleSpace (sp78) :=
  propLogic4 _ _ fact2849 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := (sp78)))

private theorem fact2851 : ¬(IndiscreteTopology (sp78)) :=
  propLogic38 _ _ _ fact2837 fact2841 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2852 : ¬(RegularSpace (sp78)) :=
  propLogic9 _ _ _ fact2850 fact2851 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2853 : ¬(CompletelyRegularSpace (sp78)) :=
  propLogic2 _ _ _ fact2847 fact2851 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2854 : CompletelyNormalSpace (sp78) :=
  propLogic3 _ _ fact2849 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-completely-normal» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2855 : NormalSpace (sp78) :=
  propLogic4 _ _ fact2854 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (sp78)))

private theorem fact2856 : TopologyByExample.UltraconnectedSpace (sp78) :=
  propLogic4 _ _ fact2849 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-ultraconnected»
    (X := (sp78)))

private theorem fact2857 : ¬(R0Space (sp78)) :=
  propLogic7 _ _ _ fact2856 fact2851 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2858 : ¬(PerfectlyNormalSpace (sp78)) :=
  propLogic0 _ _ fact2857 (fun _ ↦ «conditional_rule.perfectly-normal-implies-r0» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2859 : TopologyByExample.PathPreconnectedSpace (sp78) :=
  propLogic3 _ _ fact2856 (fun _ ↦ «conditional_rule.ultraconnected-implies-path-connected» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2860 : ¬(TopologyByExample.ArcConnectedSpace (sp78)) :=
  propLogic8 _ _ _ fact2840 fact2841 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2861 : ¬(TopologyByExample.HasDispersionPoint (sp78)) :=
    TopologyByExample.three_point_chain_not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2862 : LocallyConnectedSpace (sp78) :=
  propLogic255 _ _ _ _ fact2838 fact2861 fact2840 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X := (sp78))
    (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2863 : LocallyPathConnectedSpace (sp78) :=
  propLogic4 _ _ fact2849 (fun _ ↦
    «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2864 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp78)) :=
  propLogic7 _ _ _ fact2856 fact2860 (fun _ _ ↦
    «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2865 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp78)) :=
  propLogic1 _ _ fact2843 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2866 : ¬(TotallyDisconnectedSpace (sp78)) :=
  propLogic9 _ _ _ fact2839 fact2841 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2867 : ¬(TotallySeparatedSpace (sp78)) :=
  propLogic1 _ _ fact2845 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2868 : ¬(ZeroDimensionalSpace (sp78)) :=
  propLogic9 _ _ _ fact2839 fact2851 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2869 : ¬(DiscreteTopology (sp78)) :=
  propLogic66 _ _ _ fact2839 fact2841 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2870 : ¬(TopologicalSpace.MetrizableSpace (sp78)) :=
  propLogic0 _ _ fact2845 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2871 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp78)) :=
  propLogic0 _ _ fact2870 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp78)))

private theorem fact2872 : CountablyCompactSpace (sp78) :=
  propLogic4 _ _ fact2844 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (sp78)))

private theorem fact2873 : TopologyByExample.CountablyParacompactSpace (sp78) :=
  propLogic4 _ _ fact2872 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2874 : TopologyByExample.CountablyMetacompactSpace (sp78) :=
  propLogic3 _ _ fact2873 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp78)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2875 : ParacompactSpace (sp78) :=
  propLogic4 _ _ fact2844 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X := (sp78)))
-- 111100000000000000000000000000: sum(radial-plane, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness4 : (T0Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (T2Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (T25Space ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(NormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompactSpace ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace ((TopologyByExample.RadialPlane)
    ⊕ (TopologyByExample.RoyLattice.Space)))) := ⟨fact0, fact1, fact2, fact3, fact4, fact5, fact6,
    fact7, fact8, fact9, fact12, fact13, fact14, fact16, fact18, fact20, fact21, fact23, fact24,
    fact22, fact25, fact26, fact27, fact28, fact29, fact30, fact31, fact32, fact33, fact34⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises4 : Core.studyRow ((TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (15 : Nat).testBit i.val) :=
  Core.mk_realises 15 (dec_true fact0) (dec_true fact1) (dec_true fact2) (dec_true fact3)
    (dec_false fact4) (dec_false fact5) (dec_false fact6) (dec_false fact7) (dec_false fact8)
    (dec_false fact9) (dec_false fact12) (dec_false fact13) (dec_false fact14) (dec_false fact16)
    (dec_false fact18) (dec_false fact20) (dec_false fact21) (dec_false fact23) (dec_false fact24)
    (dec_false fact22) (dec_false fact25) (dec_false fact26) (dec_false fact27) (dec_false fact28)
    (dec_false fact29) (dec_false fact30) (dec_false fact31) (dec_false fact32) (dec_false fact33)
    (dec_false fact34)

/-- Existence of the indicated topological profile. -/
theorem existsRow4 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (15 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.RadialPlane) ⊕ (TopologyByExample.RoyLattice.Space)), inferInstance,
    realises4⟩
-- 111111000000000000000000000000: sum(mysior-space, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness8 : (T0Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (T1Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (T2Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (T25Space ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (RegularSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(NormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)))) := ⟨fact35, fact36, fact37, fact38, fact39, fact40,
    fact41, fact42, fact43, fact44, fact47, fact48, fact49, fact50, fact51, fact52, fact53, fact56,
    fact57, fact55, fact59, fact61, fact62, fact66, fact67, fact68, fact69, fact70, fact71, fact72⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises8 : Core.studyRow ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (63 : Nat).testBit i.val) :=
  Core.mk_realises 63 (dec_true fact35) (dec_true fact36) (dec_true fact37) (dec_true fact38)
    (dec_true fact39) (dec_true fact40) (dec_false fact41) (dec_false fact42) (dec_false fact43)
    (dec_false fact44) (dec_false fact47) (dec_false fact48) (dec_false fact49) (dec_false fact50)
    (dec_false fact51) (dec_false fact52) (dec_false fact53) (dec_false fact56) (dec_false fact57)
    (dec_false fact55) (dec_false fact59) (dec_false fact61) (dec_false fact62) (dec_false fact66)
    (dec_false fact67) (dec_false fact68) (dec_false fact69) (dec_false fact70) (dec_false fact71)
    (dec_false fact72)

/-- Existence of the indicated topological profile. -/
theorem existsRow8 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (63 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.RealsContinuumPower)), inferInstance, realises8⟩
-- 100000011000000000000000000000: sum(omega-one, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness16 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧
    (NormalSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact73, fact74, fact76, fact78,
    fact80, fact84, fact86, fact87, fact88, fact89, fact92, fact93, fact94, fact95, fact96, fact97,
    fact98, fact99, fact100, fact101, fact103, fact105, fact108, fact111, fact112, fact113,
    fact114, fact115, fact116, fact117⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises16 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)) = (fun
    i ↦ (385 : Nat).testBit i.val) :=
  Core.mk_realises 385 (dec_true fact73) (dec_false fact74) (dec_false fact76) (dec_false fact78)
    (dec_false fact80) (dec_false fact84) (dec_false fact86) (dec_true fact87) (dec_true fact88)
    (dec_false fact89) (dec_false fact92) (dec_false fact93) (dec_false fact94) (dec_false fact95)
    (dec_false fact96) (dec_false fact97) (dec_false fact98) (dec_false fact99) (dec_false fact100)
    (dec_false fact101) (dec_false fact103) (dec_false fact105) (dec_false fact108) (dec_false
    fact111) (dec_false fact112) (dec_false fact113) (dec_false fact114) (dec_false fact115)
    (dec_false fact116) (dec_false fact117)

/-- Existence of the indicated topological profile. -/
theorem existsRow16 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (385 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises16⟩
-- 111100000010000000000000000000: wedge(radial-plane, roy-lattice-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness23 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)))) := ⟨fact119, fact120, fact121, fact122, fact123,
    fact124, fact125, fact126, fact127, fact128, fact129, fact132, fact133, fact134, fact135,
    fact136, fact138, fact139, fact140, fact141, fact142, fact143, fact144, fact145, fact146,
    fact147, fact148, fact149, fact150, fact151⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises23 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.RoyLattice.Space)) = (fun i ↦ (1039 :
    Nat).testBit i.val) :=
  Core.mk_realises 1039 (dec_true fact119) (dec_true fact120) (dec_true fact121) (dec_true fact122)
    (dec_false fact123) (dec_false fact124) (dec_false fact125) (dec_false fact126) (dec_false
    fact127) (dec_false fact128) (dec_true fact129) (dec_false fact132) (dec_false fact133)
    (dec_false fact134) (dec_false fact135) (dec_false fact136) (dec_false fact138) (dec_false
    fact139) (dec_false fact140) (dec_false fact141) (dec_false fact142) (dec_false fact143)
    (dec_false fact144) (dec_false fact145) (dec_false fact146) (dec_false fact147) (dec_false
    fact148) (dec_false fact149) (dec_false fact150) (dec_false fact151)

/-- Existence of the indicated topological profile. -/
theorem existsRow23 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (1039 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RadialPlane)
    (TopologyByExample.RoyLattice.Space)), inferInstance, realises23⟩
-- 000000010011000000000000000000: wedge(integer-broom, indiscrete-loop-blowup(rudin-arc-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness43 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))))) := ⟨fact152,
    fact153, fact154, fact155, fact156, fact157, fact158, fact159, fact160, fact161, fact162,
    fact163, fact164, fact165, fact166, fact167, fact168, fact170, fact171, fact172, fact173,
    fact174, fact175, fact176, fact177, fact178, fact179, fact180, fact181, fact182⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises43 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) = (fun i ↦ (3200 : Nat).testBit i.val) :=
  Core.mk_realises 3200 (dec_false fact152) (dec_false fact153) (dec_false fact154) (dec_false
    fact155) (dec_false fact156) (dec_false fact157) (dec_false fact158) (dec_true fact159)
    (dec_false fact160) (dec_false fact161) (dec_true fact162) (dec_true fact163) (dec_false
    fact164) (dec_false fact165) (dec_false fact166) (dec_false fact167) (dec_false fact168)
    (dec_false fact170) (dec_false fact171) (dec_false fact172) (dec_false fact173) (dec_false
    fact174) (dec_false fact175) (dec_false fact176) (dec_false fact177) (dec_false fact178)
    (dec_false fact179) (dec_false fact180) (dec_false fact181) (dec_false fact182)

/-- Existence of the indicated topological profile. -/
theorem existsRow43 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3200 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))), inferInstance,
    realises43⟩
-- 100000010011000000000000000000: wedge(integer-broom, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness44 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)))) := ⟨fact183, fact184,
    fact185, fact186, fact187, fact188, fact189, fact190, fact191, fact192, fact193, fact194,
    fact195, fact196, fact197, fact198, fact200, fact201, fact202, fact203, fact204, fact205,
    fact206, fact207, fact208, fact209, fact210, fact211, fact212, fact213⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises44 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.RudinArcSpace)) = (fun i ↦ (3201 :
    Nat).testBit i.val) :=
  Core.mk_realises 3201 (dec_true fact183) (dec_false fact184) (dec_false fact185) (dec_false
    fact186) (dec_false fact187) (dec_false fact188) (dec_false fact189) (dec_true fact190)
    (dec_false fact191) (dec_false fact192) (dec_true fact193) (dec_true fact194) (dec_false
    fact195) (dec_false fact196) (dec_false fact197) (dec_false fact198) (dec_false fact200)
    (dec_false fact201) (dec_false fact202) (dec_false fact203) (dec_false fact204) (dec_false
    fact205) (dec_false fact206) (dec_false fact207) (dec_false fact208) (dec_false fact209)
    (dec_false fact210) (dec_false fact211) (dec_false fact212) (dec_false fact213)

/-- Existence of the indicated topological profile. -/
theorem existsRow44 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (3201 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.RudinArcSpace)), inferInstance, realises44⟩
-- 000000010011100000000000000000: wedge( rudin-arc-space, indiscrete-loop-blowup( product(
--   integer-broom, right-order-unit-interval)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness60 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1)))))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1)))))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))))) := ⟨fact221,
    fact223, fact231, fact233, fact235, fact236, fact239, fact245, fact248, fact251, fact257,
    fact260, fact268, fact271, fact274, fact276, fact279, fact280, fact282, fact284, fact286,
    fact288, fact290, fact292, fact294, fact296, fact298, fact299, fact300, fact301⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises60 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.IndiscreteLoopBlowUp
    ((TopologyByExample.IntegerBroom) × (Topology.WithUpper (Icc (0 : ℝ) 1))))) = (fun i ↦ (7296 :
    Nat).testBit i.val) :=
  Core.mk_realises 7296 (dec_false fact221) (dec_false fact223) (dec_false fact231) (dec_false
    fact233) (dec_false fact235) (dec_false fact236) (dec_false fact239) (dec_true fact245)
    (dec_false fact248) (dec_false fact251) (dec_true fact257) (dec_true fact260) (dec_true
    fact268) (dec_false fact271) (dec_false fact274) (dec_false fact276) (dec_false fact279)
    (dec_false fact280) (dec_false fact282) (dec_false fact284) (dec_false fact286) (dec_false
    fact288) (dec_false fact290) (dec_false fact292) (dec_false fact294) (dec_false fact296)
    (dec_false fact298) (dec_false fact299) (dec_false fact300) (dec_false fact301)

/-- Existence of the indicated topological profile. -/
theorem existsRow60 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7296 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.IndiscreteLoopBlowUp ((TopologyByExample.IntegerBroom) × (Topology.WithUpper
    (Icc (0 : ℝ) 1))))), inferInstance, realises60⟩
-- 100000010011100000000000000000: wedge( rudin-arc-space, wedge( right-order-unit-interval,
--   alexandroff-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness61 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))))) := ⟨fact304, fact310, fact314, fact317, fact321,
    fact324, fact327, fact331, fact332, fact333, fact335, fact337, fact339, fact341, fact343,
    fact345, fact348, fact349, fact350, fact351, fact352, fact353, fact354, fact355, fact356,
    fact357, fact358, fact359, fact360, fact361⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises61 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.RudinArcSpace) (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc
    (0 : ℝ) 1)) (TopologyByExample.AlexandroffSquare))) = (fun i ↦ (7297 : Nat).testBit i.val) :=
  Core.mk_realises 7297 (dec_true fact304) (dec_false fact310) (dec_false fact314) (dec_false
    fact317) (dec_false fact321) (dec_false fact324) (dec_false fact327) (dec_true fact331)
    (dec_false fact332) (dec_false fact333) (dec_true fact335) (dec_true fact337) (dec_true
    fact339) (dec_false fact341) (dec_false fact343) (dec_false fact345) (dec_false fact348)
    (dec_false fact349) (dec_false fact350) (dec_false fact351) (dec_false fact352) (dec_false
    fact353) (dec_false fact354) (dec_false fact355) (dec_false fact356) (dec_false fact357)
    (dec_false fact358) (dec_false fact359) (dec_false fact360) (dec_false fact361)

/-- Existence of the indicated topological profile. -/
theorem existsRow61 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (7297 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.RudinArcSpace)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper (Icc (0 : ℝ) 1))
    (TopologyByExample.AlexandroffSquare))), inferInstance, realises61⟩
-- 100000000000010000000000000000: sum(kirch-space, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness69 : (T0Space ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact362, fact363, fact364,
    fact365, fact366, fact367, fact368, fact369, fact370, fact371, fact373, fact374, fact375,
    fact376, fact377, fact378, fact379, fact380, fact381, fact382, fact383, fact384, fact385,
    fact386, fact387, fact388, fact389, fact390, fact391, fact392⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises69 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)) =
    (fun i ↦ (8193 : Nat).testBit i.val) :=
  Core.mk_realises 8193 (dec_true fact362) (dec_false fact363) (dec_false fact364) (dec_false
    fact365) (dec_false fact366) (dec_false fact367) (dec_false fact368) (dec_false fact369)
    (dec_false fact370) (dec_false fact371) (dec_false fact373) (dec_false fact374) (dec_false
    fact375) (dec_true fact376) (dec_false fact377) (dec_false fact378) (dec_false fact379)
    (dec_false fact380) (dec_false fact381) (dec_false fact382) (dec_false fact383) (dec_false
    fact384) (dec_false fact385) (dec_false fact386) (dec_false fact387) (dec_false fact388)
    (dec_false fact389) (dec_false fact390) (dec_false fact391) (dec_false fact392)

/-- Existence of the indicated topological profile. -/
theorem existsRow69 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8193 :
    Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises69⟩
-- 000001100000010000000000000000: sum(long-circle, indiscrete-loop-blowup(reals-continuum-power))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness77 : (¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower))))) ∧
    (¬(T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(T25Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (CompletelyRegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(NormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(CompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) ∧ (¬(ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))))) := ⟨fact394, fact396, fact400, fact402, fact404,
    fact406, fact408, fact411, fact414, fact417, fact420, fact421, fact422, fact424, fact425,
    fact426, fact427, fact428, fact429, fact431, fact433, fact435, fact437, fact439, fact442,
    fact444, fact446, fact448, fact451, fact454⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises77 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower))) = (fun i ↦
    (8288 : Nat).testBit i.val) :=
  Core.mk_realises 8288 (dec_false fact394) (dec_false fact396) (dec_false fact400) (dec_false
    fact402) (dec_false fact404) (dec_true fact406) (dec_true fact408) (dec_false fact411)
    (dec_false fact414) (dec_false fact417) (dec_false fact420) (dec_false fact421) (dec_false
    fact422) (dec_true fact424) (dec_false fact425) (dec_false fact426) (dec_false fact427)
    (dec_false fact428) (dec_false fact429) (dec_false fact431) (dec_false fact433) (dec_false
    fact435) (dec_false fact437) (dec_false fact439) (dec_false fact442) (dec_false fact444)
    (dec_false fact446) (dec_false fact448) (dec_false fact451) (dec_false fact454)

/-- Existence of the indicated topological profile. -/
theorem existsRow77 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8288 :
    Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))), inferInstance, realises77⟩
-- 111111100000010000000000000000: sum(long-circle, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness78 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (T1Space ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (T25Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(PreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)))) := ⟨fact455,
    fact456, fact457, fact458, fact459, fact460, fact461, fact462, fact463, fact464, fact465,
    fact466, fact467, fact468, fact469, fact470, fact471, fact473, fact474, fact472, fact475,
    fact476, fact477, fact478, fact479, fact480, fact481, fact482, fact483, fact484⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises78 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (8319 : Nat).testBit i.val) :=
  Core.mk_realises 8319 (dec_true fact455) (dec_true fact456) (dec_true fact457) (dec_true fact458)
    (dec_true fact459) (dec_true fact460) (dec_true fact461) (dec_false fact462) (dec_false
    fact463) (dec_false fact464) (dec_false fact465) (dec_false fact466) (dec_false fact467)
    (dec_true fact468) (dec_false fact469) (dec_false fact470) (dec_false fact471) (dec_false
    fact473) (dec_false fact474) (dec_false fact472) (dec_false fact475) (dec_false fact476)
    (dec_false fact477) (dec_false fact478) (dec_false fact479) (dec_false fact480) (dec_false
    fact481) (dec_false fact482) (dec_false fact483) (dec_false fact484)

/-- Existence of the indicated topological profile. -/
theorem existsRow78 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8319 :
    Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.RealsContinuumPower)),
    inferInstance, realises78⟩
-- 100000011000010000000000000000: sum(long-circle, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness84 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))
    ∧ (¬(T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ))) ∧ (CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ))) ∧ (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact485, fact486, fact487,
    fact488, fact489, fact490, fact491, fact492, fact493, fact494, fact495, fact496, fact497,
    fact498, fact499, fact500, fact501, fact502, fact503, fact504, fact505, fact506, fact507,
    fact508, fact509, fact510, fact511, fact512, fact513, fact514⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises84 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper
    ℝ)) = (fun i ↦ (8577 : Nat).testBit i.val) :=
  Core.mk_realises 8577 (dec_true fact485) (dec_false fact486) (dec_false fact487) (dec_false
    fact488) (dec_false fact489) (dec_false fact490) (dec_false fact491) (dec_true fact492)
    (dec_true fact493) (dec_false fact494) (dec_false fact495) (dec_false fact496) (dec_false
    fact497) (dec_true fact498) (dec_false fact499) (dec_false fact500) (dec_false fact501)
    (dec_false fact502) (dec_false fact503) (dec_false fact504) (dec_false fact505) (dec_false
    fact506) (dec_false fact507) (dec_false fact508) (dec_false fact509) (dec_false fact510)
    (dec_false fact511) (dec_false fact512) (dec_false fact513) (dec_false fact514)

/-- Existence of the indicated topological profile. -/
theorem existsRow84 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (8577 :
    Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises84⟩
-- 111111100010010000000000000000: wedge(closed-long-ray, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness97 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RealsContinuumPower))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.RealsContinuumPower))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.RealsContinuumPower))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)))) := ⟨fact515, fact516, fact517, fact518, fact519,
    fact520, fact521, fact522, fact523, fact524, fact525, fact526, fact527, fact528, fact529,
    fact530, fact532, fact533, fact534, fact535, fact536, fact537, fact538, fact539, fact540,
    fact541, fact542, fact543, fact544, fact545⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises97 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (9343 :
    Nat).testBit i.val) :=
  Core.mk_realises 9343 (dec_true fact515) (dec_true fact516) (dec_true fact517) (dec_true fact518)
    (dec_true fact519) (dec_true fact520) (dec_true fact521) (dec_false fact522) (dec_false
    fact523) (dec_false fact524) (dec_true fact525) (dec_false fact526) (dec_false fact527)
    (dec_true fact528) (dec_false fact529) (dec_false fact530) (dec_false fact532) (dec_false
    fact533) (dec_false fact534) (dec_false fact535) (dec_false fact536) (dec_false fact537)
    (dec_false fact538) (dec_false fact539) (dec_false fact540) (dec_false fact541) (dec_false
    fact542) (dec_false fact543) (dec_false fact544) (dec_false fact545)

/-- Existence of the indicated topological profile. -/
theorem existsRow97 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9343 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.RealsContinuumPower)), inferInstance, realises97⟩
-- 100000011010010000000000000000: wedge( mixed-ray, wedge( right-order-naturals,
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness103 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))))) := ⟨fact548, fact549, fact550, fact551, fact552,
    fact553, fact554, fact556, fact558, fact559, fact561, fact563, fact565, fact567, fact569,
    fact571, fact574, fact575, fact576, fact577, fact578, fact579, fact580, fact581, fact582,
    fact583, fact584, fact585, fact586, fact587⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises103 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (9601 : Nat).testBit i.val) :=
  Core.mk_realises 9601 (dec_true fact548) (dec_false fact549) (dec_false fact550) (dec_false
    fact551) (dec_false fact552) (dec_false fact553) (dec_false fact554) (dec_true fact556)
    (dec_true fact558) (dec_false fact559) (dec_true fact561) (dec_false fact563) (dec_false
    fact565) (dec_true fact567) (dec_false fact569) (dec_false fact571) (dec_false fact574)
    (dec_false fact575) (dec_false fact576) (dec_false fact577) (dec_false fact578) (dec_false
    fact579) (dec_false fact580) (dec_false fact581) (dec_false fact582) (dec_false fact583)
    (dec_false fact584) (dec_false fact585) (dec_false fact586) (dec_false fact587)

/-- Existence of the indicated topological profile. -/
theorem existsRow103 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (9601 :
    Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises103⟩
-- 100000000011010000000000000000: wedge(long-circle, closed-extension(real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness107 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))))) := ⟨fact588, fact589, fact590, fact591, fact592,
    fact593, fact594, fact595, fact596, fact597, fact598, fact599, fact600, fact603, fact604,
    fact605, fact608, fact609, fact610, fact611, fact612, fact613, fact614, fact615, fact616,
    fact617, fact618, fact619, fact620, fact621⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises107 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℝ))) = (fun i ↦ (11265 :
    Nat).testBit i.val) :=
  Core.mk_realises 11265 (dec_true fact588) (dec_false fact589) (dec_false fact590) (dec_false
    fact591) (dec_false fact592) (dec_false fact593) (dec_false fact594) (dec_false fact595)
    (dec_false fact596) (dec_false fact597) (dec_true fact598) (dec_true fact599) (dec_false
    fact600) (dec_true fact603) (dec_false fact604) (dec_false fact605) (dec_false fact608)
    (dec_false fact609) (dec_false fact610) (dec_false fact611) (dec_false fact612) (dec_false
    fact613) (dec_false fact614) (dec_false fact615) (dec_false fact616) (dec_false fact617)
    (dec_false fact618) (dec_false fact619) (dec_false fact620) (dec_false fact621)

/-- Existence of the indicated topological profile. -/
theorem existsRow107 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11265
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℝ))), inferInstance, realises107⟩
-- 100000011011010000000000000000: wedge( mixed-ray, wedge( closed-extension( right-order-naturals),
--   long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness115 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))))) := ⟨fact626, fact627, fact628, fact629, fact630,
    fact631, fact632, fact636, fact640, fact641, fact645, fact647, fact651, fact655, fact657,
    fact660, fact665, fact666, fact667, fact668, fact669, fact670, fact671, fact672, fact673,
    fact674, fact675, fact676, fact677, fact678⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises115 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (11649 : Nat).testBit i.val) :=
  Core.mk_realises 11649 (dec_true fact626) (dec_false fact627) (dec_false fact628) (dec_false
    fact629) (dec_false fact630) (dec_false fact631) (dec_false fact632) (dec_true fact636)
    (dec_true fact640) (dec_false fact641) (dec_true fact645) (dec_true fact647) (dec_false
    fact651) (dec_true fact655) (dec_false fact657) (dec_false fact660) (dec_false fact665)
    (dec_false fact666) (dec_false fact667) (dec_false fact668) (dec_false fact669) (dec_false
    fact670) (dec_false fact671) (dec_false fact672) (dec_false fact673) (dec_false fact674)
    (dec_false fact675) (dec_false fact676) (dec_false fact677) (dec_false fact678)

/-- Existence of the indicated topological profile. -/
theorem existsRow115 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (11649
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (OnePoint TopologyByExample.OpenLongRay))), inferInstance, realises115⟩
-- 000001100000011000000000000000: sum(indiscrete-pair, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness140 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (CompletelyRegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) := ⟨fact679, fact680,
    fact681, fact682, fact683, fact684, fact685, fact686, fact687, fact688, fact690, fact691,
    fact692, fact693, fact694, fact695, fact696, fact697, fact698, fact699, fact700, fact701,
    fact703, fact704, fact705, fact706, fact707, fact708, fact709, fact710⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises140 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (24672 : Nat).testBit i.val) :=
  Core.mk_realises 24672 (dec_false fact679) (dec_false fact680) (dec_false fact681) (dec_false
    fact682) (dec_false fact683) (dec_true fact684) (dec_true fact685) (dec_false fact686)
    (dec_false fact687) (dec_false fact688) (dec_false fact690) (dec_false fact691) (dec_false
    fact692) (dec_true fact693) (dec_true fact694) (dec_false fact695) (dec_false fact696)
    (dec_false fact697) (dec_false fact698) (dec_false fact699) (dec_false fact700) (dec_false
    fact701) (dec_false fact703) (dec_false fact704) (dec_false fact705) (dec_false fact706)
    (dec_false fact707) (dec_false fact708) (dec_false fact709) (dec_false fact710)

/-- Existence of the indicated topological profile. -/
theorem existsRow140 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24672
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)), inferInstance, realises140⟩
-- 100000010000011000000000000000: sum(poset-two-zeros, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness142 : (T0Space ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact711, fact712, fact713,
    fact714, fact715, fact716, fact717, fact718, fact719, fact720, fact722, fact723, fact724,
    fact725, fact726, fact727, fact728, fact729, fact730, fact731, fact732, fact733, fact734,
    fact735, fact736, fact737, fact738, fact739, fact740, fact741⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises142 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)) =
    (fun i ↦ (24705 : Nat).testBit i.val) :=
  Core.mk_realises 24705 (dec_true fact711) (dec_false fact712) (dec_false fact713) (dec_false
    fact714) (dec_false fact715) (dec_false fact716) (dec_false fact717) (dec_true fact718)
    (dec_false fact719) (dec_false fact720) (dec_false fact722) (dec_false fact723) (dec_false
    fact724) (dec_true fact725) (dec_true fact726) (dec_false fact727) (dec_false fact728)
    (dec_false fact729) (dec_false fact730) (dec_false fact731) (dec_false fact732) (dec_false
    fact733) (dec_false fact734) (dec_false fact735) (dec_false fact736) (dec_false fact737)
    (dec_false fact738) (dec_false fact739) (dec_false fact740) (dec_false fact741)

/-- Existence of the indicated topological profile. -/
theorem existsRow142 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24705
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises142⟩
-- 000001110000011000000000000000: sum(indiscrete-pair, rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness143 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (RegularSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.RudinArcSpace)))) := ⟨fact742, fact743, fact744, fact745, fact746, fact747,
    fact748, fact749, fact750, fact751, fact753, fact754, fact755, fact756, fact757, fact758,
    fact759, fact760, fact761, fact762, fact763, fact764, fact765, fact766, fact767, fact768,
    fact769, fact770, fact771, fact772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises143 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)) =
    (fun i ↦ (24800 : Nat).testBit i.val) :=
  Core.mk_realises 24800 (dec_false fact742) (dec_false fact743) (dec_false fact744) (dec_false
    fact745) (dec_false fact746) (dec_true fact747) (dec_true fact748) (dec_true fact749)
    (dec_false fact750) (dec_false fact751) (dec_false fact753) (dec_false fact754) (dec_false
    fact755) (dec_true fact756) (dec_true fact757) (dec_false fact758) (dec_false fact759)
    (dec_false fact760) (dec_false fact761) (dec_false fact762) (dec_false fact763) (dec_false
    fact764) (dec_false fact765) (dec_false fact766) (dec_false fact767) (dec_false fact768)
    (dec_false fact769) (dec_false fact770) (dec_false fact771) (dec_false fact772)

/-- Existence of the indicated topological profile. -/
theorem existsRow143 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24800
    : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.RudinArcSpace)), inferInstance, realises143⟩
-- 100000011000011000000000000000: sum(right-order-reals, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness145 : (T0Space ((Topology.WithUpper ℝ) ⊕ (Prop))) ∧ (¬(T1Space ((Topology.WithUpper
    ℝ) ⊕ (Prop)))) ∧ (¬(T2Space ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(T25Space
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(RegularSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(CompletelyRegularSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (NormalSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))
    ∧ (¬(PerfectlyNormalSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (LocallyConnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))
    ∧ (LocallyPathConnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(ZeroDimensionalSpace ((Topology.WithUpper ℝ) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(DiscreteTopology ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧ (¬(CompactSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) ∧
    (¬(ParacompactSpace ((Topology.WithUpper ℝ) ⊕ (Prop)))) := ⟨fact773, fact774, fact775, fact776,
    fact777, fact778, fact779, fact780, fact781, fact782, fact784, fact785, fact786, fact787,
    fact788, fact789, fact790, fact791, fact792, fact793, fact794, fact795, fact796, fact797,
    fact798, fact800, fact804, fact805, fact806, fact807⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises145 : Core.studyRow ((Topology.WithUpper ℝ) ⊕ (Prop)) = (fun i ↦ (24961 :
    Nat).testBit i.val) :=
  Core.mk_realises 24961 (dec_true fact773) (dec_false fact774) (dec_false fact775) (dec_false
    fact776) (dec_false fact777) (dec_false fact778) (dec_false fact779) (dec_true fact780)
    (dec_true fact781) (dec_false fact782) (dec_false fact784) (dec_false fact785) (dec_false
    fact786) (dec_true fact787) (dec_true fact788) (dec_false fact789) (dec_false fact790)
    (dec_false fact791) (dec_false fact792) (dec_false fact793) (dec_false fact794) (dec_false
    fact795) (dec_false fact796) (dec_false fact797) (dec_false fact798) (dec_false fact800)
    (dec_false fact804) (dec_false fact805) (dec_false fact806) (dec_false fact807)

/-- Existence of the indicated topological profile. -/
theorem existsRow145 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (24961
    : Nat).testBit i.val) :=
  ⟨((Topology.WithUpper ℝ) ⊕ (Prop)), inferInstance, realises145⟩
-- 100000000011011000000000000000: wedge(real-line, closed-extension(real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness148 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension
    (ℝ))))) := ⟨fact808, fact809, fact810, fact811, fact812, fact813, fact814, fact815, fact816,
    fact817, fact818, fact819, fact820, fact821, fact822, fact823, fact825, fact826, fact824,
    fact827, fact828, fact829, fact830, fact831, fact832, fact833, fact834, fact835, fact836,
    fact837⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises148 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.ClosedExtension (ℝ))) = (fun i ↦ (27649 : Nat).testBit i.val) :=
  Core.mk_realises 27649 (dec_true fact808) (dec_false fact809) (dec_false fact810) (dec_false
    fact811) (dec_false fact812) (dec_false fact813) (dec_false fact814) (dec_false fact815)
    (dec_false fact816) (dec_false fact817) (dec_true fact818) (dec_true fact819) (dec_false
    fact820) (dec_true fact821) (dec_true fact822) (dec_false fact823) (dec_false fact825)
    (dec_false fact826) (dec_false fact824) (dec_false fact827) (dec_false fact828) (dec_false
    fact829) (dec_false fact830) (dec_false fact831) (dec_false fact832) (dec_false fact833)
    (dec_false fact834) (dec_false fact835) (dec_false fact836) (dec_false fact837)

/-- Existence of the indicated topological profile. -/
theorem existsRow148 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27649
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.ClosedExtension (ℝ))), inferInstance,
    realises148⟩
-- 000001100011011000000000000000: indiscrete-tail-blowup(reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness151 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)))) := ⟨fact838,
    fact839, fact842, fact843, fact844, fact845, fact846, fact847, fact848, fact849, fact850,
    fact840, fact841, fact851, fact852, fact853, fact854, fact855, fact856, fact857, fact858,
    fact859, fact860, fact861, fact863, fact864, fact865, fact866, fact867, fact868⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises151 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (27744 : Nat).testBit i.val) :=
  Core.mk_realises 27744 (dec_false fact838) (dec_false fact839) (dec_false fact842) (dec_false
    fact843) (dec_false fact844) (dec_true fact845) (dec_true fact846) (dec_false fact847)
    (dec_false fact848) (dec_false fact849) (dec_true fact850) (dec_true fact840) (dec_false
    fact841) (dec_true fact851) (dec_true fact852) (dec_false fact853) (dec_false fact854)
    (dec_false fact855) (dec_false fact856) (dec_false fact857) (dec_false fact858) (dec_false
    fact859) (dec_false fact860) (dec_false fact861) (dec_false fact863) (dec_false fact864)
    (dec_false fact865) (dec_false fact866) (dec_false fact867) (dec_false fact868)

/-- Existence of the indicated topological profile. -/
theorem existsRow151 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27744
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RealsContinuumPower)), inferInstance,
    realises151⟩
-- 000001110011011000000000000000: indiscrete-tail-blowup(rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness154 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)))) :=
    ⟨Shared01.fact451, Shared01.fact454, Shared01.fact442, Shared01.fact443, Shared01.fact444,
    Shared01.fact450, Shared01.fact436, Shared01.fact448, Shared01.fact435, Shared01.fact432,
    Shared01.fact437, Shared01.fact441, Shared01.fact429, Shared01.fact447, fact869,
    Shared01.fact446, Shared01.fact430, Shared01.fact445, Shared01.fact453, Shared01.fact455,
    Shared01.fact456, Shared01.fact457, Shared01.fact439, Shared01.fact452, Shared01.fact440,
    Shared01.fact433, Shared01.fact434, Shared01.fact438, Shared01.fact431, Shared01.fact449⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises154 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.RudinArcSpace)) = (fun i ↦ (27872 : Nat).testBit i.val) :=
  Core.mk_realises 27872 (dec_false Shared01.fact451) (dec_false Shared01.fact454) (dec_false
    Shared01.fact442) (dec_false Shared01.fact443) (dec_false Shared01.fact444) (dec_true
    Shared01.fact450) (dec_true Shared01.fact436) (dec_true Shared01.fact448) (dec_false
    Shared01.fact435) (dec_false Shared01.fact432) (dec_true Shared01.fact437) (dec_true
    Shared01.fact441) (dec_false Shared01.fact429) (dec_true Shared01.fact447) (dec_true fact869)
    (dec_false Shared01.fact446) (dec_false Shared01.fact430) (dec_false Shared01.fact445)
    (dec_false Shared01.fact453) (dec_false Shared01.fact455) (dec_false Shared01.fact456)
    (dec_false Shared01.fact457) (dec_false Shared01.fact439) (dec_false Shared01.fact452)
    (dec_false Shared01.fact440) (dec_false Shared01.fact433) (dec_false Shared01.fact434)
    (dec_false Shared01.fact438) (dec_false Shared01.fact431) (dec_false Shared01.fact449)

/-- Existence of the indicated topological profile. -/
theorem existsRow154 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (27872
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.RudinArcSpace)), inferInstance,
    realises154⟩
-- 000000011011011000000000000000: wedge(mixed-ray, indiscrete-loop-blowup(right-order-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness155 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ)))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))))) := ⟨fact872, fact874,
    fact879, fact881, fact883, fact884, fact886, fact888, fact890, fact892, fact894, fact896,
    fact899, fact901, fact903, fact905, fact908, fact909, fact911, fact913, fact915, fact917,
    fact919, fact921, fact923, fact925, fact927, fact928, fact929, fact930⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises155 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))) =
    (fun i ↦ (28032 : Nat).testBit i.val) :=
  Core.mk_realises 28032 (dec_false fact872) (dec_false fact874) (dec_false fact879) (dec_false
    fact881) (dec_false fact883) (dec_false fact884) (dec_false fact886) (dec_true fact888)
    (dec_true fact890) (dec_false fact892) (dec_true fact894) (dec_true fact896) (dec_false
    fact899) (dec_true fact901) (dec_true fact903) (dec_false fact905) (dec_false fact908)
    (dec_false fact909) (dec_false fact911) (dec_false fact913) (dec_false fact915) (dec_false
    fact917) (dec_false fact919) (dec_false fact921) (dec_false fact923) (dec_false fact925)
    (dec_false fact927) (dec_false fact928) (dec_false fact929) (dec_false fact930)

/-- Existence of the indicated topological profile. -/
theorem existsRow155 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (28032
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper ℕ))), inferInstance, realises155⟩
-- 100000011011011000000000000000: wedge( mixed-ray, wedge( closed-extension( right-order-naturals),
--   long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness156 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))))) :=
    ⟨fact933, fact934, fact935, fact936, fact937, fact938, fact939, fact941, fact943, fact944,
    fact946, fact948, fact950, fact952, fact954, fact956, fact960, fact961, fact962, fact963,
    fact964, fact965, fact966, fact967, fact968, fact969, fact970, fact971, fact972, fact973⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises156 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ)) (TopologyByExample.LongLine))) =
    (fun i ↦ (28033 : Nat).testBit i.val) :=
  Core.mk_realises 28033 (dec_true fact933) (dec_false fact934) (dec_false fact935) (dec_false
    fact936) (dec_false fact937) (dec_false fact938) (dec_false fact939) (dec_true fact941)
    (dec_true fact943) (dec_false fact944) (dec_true fact946) (dec_true fact948) (dec_false
    fact950) (dec_true fact952) (dec_true fact954) (dec_false fact956) (dec_false fact960)
    (dec_false fact961) (dec_false fact962) (dec_false fact963) (dec_false fact964) (dec_false
    fact965) (dec_false fact966) (dec_false fact967) (dec_false fact968) (dec_false fact969)
    (dec_false fact970) (dec_false fact971) (dec_false fact972) (dec_false fact973)

/-- Existence of the indicated topological profile. -/
theorem existsRow156 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (28033
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedExtension (Topology.WithUpper ℕ))
    (TopologyByExample.LongLine))), inferInstance, realises156⟩
-- 000001100011111000000000000000: indiscrete-loop-blowup(reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness162 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)))) := ⟨fact393,
    fact395, fact399, fact401, fact403, fact405, fact407, fact410, fact413, fact416, fact974,
    fact975, fact976, fact423, fact397, fact398, fact977, fact978, fact979, fact430, fact432,
    fact434, fact436, fact438, fact441, fact443, fact445, fact447, fact450, fact453⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises162 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (31840 : Nat).testBit i.val) :=
  Core.mk_realises 31840 (dec_false fact393) (dec_false fact395) (dec_false fact399) (dec_false
    fact401) (dec_false fact403) (dec_true fact405) (dec_true fact407) (dec_false fact410)
    (dec_false fact413) (dec_false fact416) (dec_true fact974) (dec_true fact975) (dec_true
    fact976) (dec_true fact423) (dec_true fact397) (dec_false fact398) (dec_false fact977)
    (dec_false fact978) (dec_false fact979) (dec_false fact430) (dec_false fact432) (dec_false
    fact434) (dec_false fact436) (dec_false fact438) (dec_false fact441) (dec_false fact443)
    (dec_false fact445) (dec_false fact447) (dec_false fact450) (dec_false fact453)

/-- Existence of the indicated topological profile. -/
theorem existsRow162 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31840
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RealsContinuumPower)), inferInstance,
    realises162⟩
-- 000001110011111000000000000000: indiscrete-loop-blowup(rudin-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness165 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)))) :=
    ⟨Shared01.fact411, Shared01.fact414, Shared01.fact397, Shared01.fact398, Shared01.fact399,
    Shared01.fact410, Shared01.fact390, Shared01.fact404, Shared01.fact386, Shared01.fact383,
    Shared01.fact391, Shared01.fact408, Shared01.fact374, Shared01.fact403, Shared01.fact395,
    Shared01.fact396, Shared01.fact375, Shared01.fact401, Shared01.fact413, Shared01.fact415,
    Shared01.fact416, Shared01.fact417, Shared01.fact393, Shared01.fact412, Shared01.fact394,
    Shared01.fact384, Shared01.fact385, Shared01.fact392, Shared01.fact380, Shared01.fact407⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises165 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.RudinArcSpace)) = (fun i ↦ (31968 : Nat).testBit i.val) :=
  Core.mk_realises 31968 (dec_false Shared01.fact411) (dec_false Shared01.fact414) (dec_false
    Shared01.fact397) (dec_false Shared01.fact398) (dec_false Shared01.fact399) (dec_true
    Shared01.fact410) (dec_true Shared01.fact390) (dec_true Shared01.fact404) (dec_false
    Shared01.fact386) (dec_false Shared01.fact383) (dec_true Shared01.fact391) (dec_true
    Shared01.fact408) (dec_true Shared01.fact374) (dec_true Shared01.fact403) (dec_true
    Shared01.fact395) (dec_false Shared01.fact396) (dec_false Shared01.fact375) (dec_false
    Shared01.fact401) (dec_false Shared01.fact413) (dec_false Shared01.fact415) (dec_false
    Shared01.fact416) (dec_false Shared01.fact417) (dec_false Shared01.fact393) (dec_false
    Shared01.fact412) (dec_false Shared01.fact394) (dec_false Shared01.fact384) (dec_false
    Shared01.fact385) (dec_false Shared01.fact392) (dec_false Shared01.fact380) (dec_false
    Shared01.fact407)

/-- Existence of the indicated topological profile. -/
theorem existsRow165 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (31968
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.RudinArcSpace)), inferInstance,
    realises165⟩
-- 000000011011111000000000000000: wedge( mixed-ray, indiscrete-loop-blowup(
--   right-order-unit-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness166 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1))))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1))))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))))) := ⟨fact982, fact984, fact988, fact990, fact992, fact993, fact995, fact997,
    fact999, fact1002, fact1004, fact1006, fact1008, fact1011, fact1013, fact1015, fact1018,
    fact1019, fact1021, fact1023, fact1025, fact1027, fact1029, fact1031, fact1033, fact1035,
    fact1037, fact1038, fact1039, fact1040⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises166 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc
    (0 : ℝ) 1)))) = (fun i ↦ (32128 : Nat).testBit i.val) :=
  Core.mk_realises 32128 (dec_false fact982) (dec_false fact984) (dec_false fact988) (dec_false
    fact990) (dec_false fact992) (dec_false fact993) (dec_false fact995) (dec_true fact997)
    (dec_true fact999) (dec_false fact1002) (dec_true fact1004) (dec_true fact1006) (dec_true
    fact1008) (dec_true fact1011) (dec_true fact1013) (dec_false fact1015) (dec_false fact1018)
    (dec_false fact1019) (dec_false fact1021) (dec_false fact1023) (dec_false fact1025) (dec_false
    fact1027) (dec_false fact1029) (dec_false fact1031) (dec_false fact1033) (dec_false fact1035)
    (dec_false fact1037) (dec_false fact1038) (dec_false fact1039) (dec_false fact1040)

/-- Existence of the indicated topological profile. -/
theorem existsRow166 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (32128
    : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.MixedRay)
    (TopologyByExample.IndiscreteLoopBlowUp (Topology.WithUpper (Icc (0 : ℝ) 1)))), inferInstance,
    realises166⟩
-- 100000000000011100000000000000: sum(half-disc, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness170 : (T0Space ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HalfDisc) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (Topology.WithUpper ℝ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (Topology.WithUpper ℝ))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (Topology.WithUpper ℝ))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact1041, fact1042, fact1043,
    fact1044, fact1045, fact1046, fact1047, fact1048, fact1049, fact1050, fact1052, fact1053,
    fact1054, fact1055, fact1056, fact1057, fact1058, fact1059, fact1060, fact1061, fact1062,
    fact1063, fact1064, fact1065, fact1066, fact1067, fact1068, fact1069, fact1070, fact1071⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises170 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)) = (fun
    i ↦ (57345 : Nat).testBit i.val) :=
  Core.mk_realises 57345 (dec_true fact1041) (dec_false fact1042) (dec_false fact1043) (dec_false
    fact1044) (dec_false fact1045) (dec_false fact1046) (dec_false fact1047) (dec_false fact1048)
    (dec_false fact1049) (dec_false fact1050) (dec_false fact1052) (dec_false fact1053) (dec_false
    fact1054) (dec_true fact1055) (dec_true fact1056) (dec_true fact1057) (dec_false fact1058)
    (dec_false fact1059) (dec_false fact1060) (dec_false fact1061) (dec_false fact1062) (dec_false
    fact1063) (dec_false fact1064) (dec_false fact1065) (dec_false fact1066) (dec_false fact1067)
    (dec_false fact1068) (dec_false fact1069) (dec_false fact1070) (dec_false fact1071)

/-- Existence of the indicated topological profile. -/
theorem existsRow170 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57345
    : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (Topology.WithUpper ℝ)), inferInstance, realises170⟩
-- 000001100000011100000000000000: sum(double-pointed-reals, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness178 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (CompletelyRegularSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))))
    ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyConnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (LocallyPathConnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)))) := ⟨fact1072, fact1073,
    fact1074, fact1075, fact1076, fact1077, fact1078, fact1079, fact1080, fact1081, fact1084,
    fact1085, fact1086, fact1087, fact1088, fact1089, fact1090, fact1092, fact1093, fact1094,
    fact1095, fact1096, fact1097, fact1098, fact1099, fact1100, fact1101, fact1102, fact1103,
    fact1104⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises178 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.RealsContinuumPower)) = (fun i ↦ (57440 : Nat).testBit i.val) :=
  Core.mk_realises 57440 (dec_false fact1072) (dec_false fact1073) (dec_false fact1074) (dec_false
    fact1075) (dec_false fact1076) (dec_true fact1077) (dec_true fact1078) (dec_false fact1079)
    (dec_false fact1080) (dec_false fact1081) (dec_false fact1084) (dec_false fact1085) (dec_false
    fact1086) (dec_true fact1087) (dec_true fact1088) (dec_true fact1089) (dec_false fact1090)
    (dec_false fact1092) (dec_false fact1093) (dec_false fact1094) (dec_false fact1095) (dec_false
    fact1096) (dec_false fact1097) (dec_false fact1098) (dec_false fact1099) (dec_false fact1100)
    (dec_false fact1101) (dec_false fact1102) (dec_false fact1103) (dec_false fact1104)

/-- Existence of the indicated topological profile. -/
theorem existsRow178 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57440
    : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.RealsContinuumPower)), inferInstance,
    realises178⟩
-- 111111100000011100000000000000: sum(unit-interval, reals-continuum-power)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness179 : (T0Space ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (T1Space ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (T2Space ((unitInterval)
    ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (T25Space ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower))) ∧ (RegularSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (¬(NormalSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (LocallyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TotallySeparatedSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(DiscreteTopology ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(CompactSpace ((unitInterval)
    ⊕ (TopologyByExample.RealsContinuumPower)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.RealsContinuumPower)))) := ⟨fact1105, fact1106, fact1107, fact1108,
    fact1109, fact1110, fact1111, fact1112, fact1113, fact1114, fact1116, fact1117, fact1118,
    fact1119, fact1120, fact1121, fact1122, fact1124, fact1125, fact1123, fact1126, fact1127,
    fact1128, fact1129, fact1130, fact1133, fact1135, fact1136, fact1137, fact1138⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises179 : Core.studyRow ((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)) =
    (fun i ↦ (57471 : Nat).testBit i.val) :=
  Core.mk_realises 57471 (dec_true fact1105) (dec_true fact1106) (dec_true fact1107) (dec_true
    fact1108) (dec_true fact1109) (dec_true fact1110) (dec_true fact1111) (dec_false fact1112)
    (dec_false fact1113) (dec_false fact1114) (dec_false fact1116) (dec_false fact1117) (dec_false
    fact1118) (dec_true fact1119) (dec_true fact1120) (dec_true fact1121) (dec_false fact1122)
    (dec_false fact1124) (dec_false fact1125) (dec_false fact1123) (dec_false fact1126) (dec_false
    fact1127) (dec_false fact1128) (dec_false fact1129) (dec_false fact1130) (dec_false fact1133)
    (dec_false fact1135) (dec_false fact1136) (dec_false fact1137) (dec_false fact1138)

/-- Existence of the indicated topological profile. -/
theorem existsRow179 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦ (57471
    : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.RealsContinuumPower)), inferInstance, realises179⟩
-- 100000010000011100000000000000: sum(continuum-cube, right-order-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness181 : (T0Space ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ))) ∧
    (¬(T1Space ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T2Space
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(T25Space
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(RegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (NormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper
    ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ContinuumCube) ⊕
    (Topology.WithUpper ℝ)))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(CompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)))) := ⟨fact1139, fact1140,
    fact1141, fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1148, fact1150,
    fact1151, fact1152, fact1153, fact1154, fact1155, fact1156, fact1157, fact1158, fact1159,
    fact1160, fact1161, fact1162, fact1163, fact1164, fact1165, fact1166, fact1167, fact1168,
    fact1169⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises181 : Core.studyRow ((TopologyByExample.ContinuumCube) ⊕ (Topology.WithUpper ℝ)) =
    (fun i ↦ (57473 : Nat).testBit i.val) :=
  Core.mk_realises 57473 (dec_true fact1139) (dec_false fact1140) (dec_false fact1141) (dec_false
    fact1142) (dec_false fact1143) (dec_false fact1144) (dec_false fact1145) (dec_true fact1146)
    (dec_false fact1147) (dec_false fact1148) (dec_false fact1150) (dec_false fact1151) (dec_false
    fact1152) (dec_true fact1153) (dec_true fact1154) (dec_true fact1155) (dec_false fact1156)
    (dec_false fact1157) (dec_false fact1158) (dec_false fact1159) (dec_false fact1160) (dec_false
    fact1161) (dec_false fact1162) (dec_false fact1163) (dec_false fact1164) (dec_false fact1165)
    (dec_false fact1166) (dec_false fact1167) (dec_false fact1168) (dec_false fact1169)

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard13
