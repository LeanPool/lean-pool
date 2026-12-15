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
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrder
public import LeanPool.TopologyByExample.Spaces.LongLexicographicProduct
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart01
import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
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
import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard09.Part1

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TopologyByExample.CountablyMetacompactSpace (sp59)) :=
  propLogic97 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic32 _ _ fact1004 («conditional_rule.pathless-cone-countably-metacompact-reflection» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(CompactSpace (sp39)) :=
  propLogic13 _ _ fact995 («conditional_rule.pathless-cone-compact» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(ParacompactSpace (sp59)) :=
  propLogic100 _ _ _ fact62 («conditional_rule.sum-paracompact» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(ParacompactSpace (sp39)) :=
  propLogic13 _ _ fact1007 («conditional_rule.pathless-cone-paracompact» (X := (sp59)))

private theorem fact1009 : T0Space ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact512 Shared02.fact665 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : T0Space (sp25) :=
  propLogic105 _ _ fact1009 («conditional_rule.pathless-cone-t0» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1011 : T1Space ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact513 Shared02.fact664 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : T1Space (sp25) :=
  propLogic105 _ _ fact1011 («conditional_rule.pathless-cone-t1» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1013 : T2Space ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact490 Shared02.fact663 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : T2Space (sp25) :=
  propLogic4 _ _ fact1013 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1015 : T25Space ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact514 Shared02.fact677 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X := (TopologyByExample.IrregularLattice)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : T25Space (sp25) :=
  propLogic105 _ _ fact1015 («conditional_rule.pathless-cone-urysohn» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact506 Shared02.fact666 (fun _ _ ↦
    «conditional_rule.product-functionally-hausdorff.forward» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : TopologyByExample.FunctionallyHausdorffSpace (sp25) :=
  propLogic105 _ _ fact1017 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem condition1019 : Nonempty TopologyByExample.IrregularLattice := by
  have h2111 : Nonempty TopologyByExample.IrregularLattice :=
    ⟨TopologyByExample.IrregularLattice.corner⟩
  exact h2111

private theorem fact1020 : ¬(RegularSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2112 : Nonempty TopologyByExample.IrregularLattice := condition1019
  have _h2113 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact486 («conditional_rule.product-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(RegularSpace (sp25)) :=
  propLogic107 _ _ fact1020 («conditional_rule.pathless-cone-regular» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1022 : ¬(CompletelyRegularSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2118 : Nonempty TopologyByExample.IrregularLattice := condition1019
  have _h2119 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact495 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic32 _ _ fact1022 («conditional_rule.pathless-cone-completely-regular-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1024 : ¬(TopologyByExample.CountablyParacompactSpace
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2124 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact504 («conditional_rule.product-countably-paracompact-first-factor»
    (X := (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(NormalSpace (sp25)) :=
  propLogic32 _ _ fact1024 («conditional_rule.pathless-cone-normal-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1026 : ¬(CompletelyNormalSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2129 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact498 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic32 _ _ fact1026 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1028 : ¬(PerfectlyNormalSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2134 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact511 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic32 _ _ fact1028 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : PreconnectedSpace (sp25) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1031 : TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact509 Shared02.fact676 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : TopologyByExample.TotallyPathDisconnectedSpace (sp25) :=
  propLogic4 _ _ fact1031 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem condition1033 : Nonempty ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) := by
  have h2147 : Nonempty TopologyByExample.IrregularLattice := condition1019
  let : Nonempty TopologyByExample.IrregularLattice := h2147
  have h2148 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  let : Nonempty TopologyByExample.NaturalsContinuumPower := h2148
  have h2146 : Nonempty ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) := inferInstance
  exact h2146

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h2149 : Nonempty ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower)) := condition1033
  propLogic24 _ _ fact1013 («conditional_rule.pathless-cone-not-biconnected» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1035 : ¬(Subsingleton (sp25)) :=
  propLogic1 _ _ fact1034 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(TopologyByExample.PathPreconnectedSpace (sp25)) :=
  propLogic2 _ _ _ fact1032 fact1035 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic0 _ _ fact1036 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp25)))

private theorem fact1038 : ¬(LocallyConnectedSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2157 : Nonempty TopologyByExample.IrregularLattice := condition1019
  have _h2158 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact508 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(LocallyConnectedSpace (sp25)) :=
  propLogic32 _ _ fact1038 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(LocallyPathConnectedSpace (sp25)) :=
  propLogic1 _ _ fact1039 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp25)) :=
  propLogic0 _ _ fact1040 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact1034 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

private theorem fact1043 : ¬(TopologyByExample.PseudocompactSpace
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2170 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact482 («conditional_rule.product-pseudocompact-first-factor» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

private theorem fact1044 : ¬(TopologyByExample.PseudocompactSpace (sp25)) :=
  propLogic32 _ _ fact1043 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(TopologyByExample.StronglyConnectedSpace (sp25)) :=
  propLogic1 _ _ fact1044 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp25)))

private theorem fact1046 : ¬(CompactSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2178 : Nonempty TopologyByExample.IrregularLattice := condition1019
  have _h2179 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic100 _ _ _ Shared03.fact484 («conditional_rule.product-compact» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

private theorem fact1047 : ¬(WeaklyLocallyCompactSpace (sp25)) :=
  propLogic32 _ _ fact1046 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X
    := ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(DiscreteTopology (sp25)) :=
  propLogic0 _ _ fact1047 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic9 _ _ _ fact1030 fact1048 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic1 _ _ fact1049 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic1 _ _ fact1023 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic8 _ _ _ fact1012 fact1049 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic0 _ _ fact1021 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic0 _ _ fact1053 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp25)))

private theorem fact1055 : ¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2196 : Nonempty TopologyByExample.IrregularLattice := condition1019
  propLogic28 _ _ Shared02.fact659 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TopologyByExample.CountablyMetacompactSpace (sp25)) :=
  propLogic32 _ _ fact1055 («conditional_rule.pathless-cone-countably-metacompact-reflection» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(CompactSpace (sp25)) :=
  propLogic13 _ _ fact1046 («conditional_rule.pathless-cone-compact» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1058 : ¬(ParacompactSpace ((TopologyByExample.IrregularLattice) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2203 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact503 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(ParacompactSpace (sp25)) :=
  propLogic13 _ _ fact1058 («conditional_rule.pathless-cone-paracompact» (X :=
    ((TopologyByExample.IrregularLattice) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : T0Space (sp35) :=
  propLogic105 _ _ fact508 («conditional_rule.pathless-cone-t0» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : T1Space (sp35) :=
  propLogic105 _ _ fact510 («conditional_rule.pathless-cone-t1» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : T2Space (sp35) :=
  propLogic4 _ _ fact512 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : T25Space (sp35) :=
  propLogic105 _ _ fact514 («conditional_rule.pathless-cone-urysohn» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : TopologyByExample.FunctionallyHausdorffSpace (sp35) :=
  propLogic105 _ _ fact516 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : RegularSpace (sp35) :=
  propLogic105 _ _ fact518 («conditional_rule.pathless-cone-regular» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic32 _ _ fact521 («conditional_rule.pathless-cone-completely-regular-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1067 : ¬(TopologyByExample.CountablyParacompactSpace
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2222 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact963 («conditional_rule.product-countably-paracompact-first-factor»
    (X := (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(NormalSpace (sp35)) :=
  propLogic32 _ _ fact1067 («conditional_rule.pathless-cone-normal-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic32 _ _ fact525 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic32 _ _ fact527 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : PreconnectedSpace (sp35) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X := ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1072 : TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower)) :=
  propLogic5 _ _ _ Shared03.fact952 Shared02.fact676 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X := (TopologyByExample.Mysior))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : TopologyByExample.TotallyPathDisconnectedSpace (sp35) :=
  propLogic4 _ _ fact1072 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  have _h2238 : Nonempty ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))
    := condition537
  propLogic24 _ _ fact512 («conditional_rule.pathless-cone-not-biconnected» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

private theorem fact1075 : ¬(Subsingleton (sp35)) :=
  propLogic1 _ _ fact1074 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  propLogic2 _ _ _ fact1073 fact1075 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact1076 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(LocallyConnectedSpace (sp35)) :=
  propLogic32 _ _ fact532 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic1 _ _ fact1078 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic0 _ _ fact1079 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact1074 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

private theorem fact1082 : ¬(TopologyByExample.PseudocompactSpace ((TopologyByExample.Mysior) ×
    (TopologyByExample.NaturalsContinuumPower))) :=
  have _h2255 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic28 _ _ Shared03.fact989 («conditional_rule.product-pseudocompact-first-factor» (X :=
    (TopologyByExample.Mysior)) (Y := (TopologyByExample.NaturalsContinuumPower)))

private theorem fact1083 : ¬(TopologyByExample.PseudocompactSpace (sp35)) :=
  propLogic32 _ _ fact1082 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic1 _ _ fact1083 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp35)))

private theorem fact1085 : ¬(WeaklyLocallyCompactSpace (sp35)) :=
  propLogic32 _ _ fact554 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(DiscreteTopology (sp35)) :=
  propLogic0 _ _ fact1085 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic9 _ _ _ fact1071 fact1086 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic1 _ _ fact1087 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic1 _ _ fact1066 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1090 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic8 _ _ _ fact1061 fact1087 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1070 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic0 _ _ fact1091 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologyByExample.CountablyMetacompactSpace (sp35)) :=
  propLogic32 _ _ fact552 («conditional_rule.pathless-cone-countably-metacompact-reflection» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(CompactSpace (sp35)) :=
  propLogic13 _ _ fact554 («conditional_rule.pathless-cone-compact» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(ParacompactSpace (sp35)) :=
  propLogic13 _ _ fact556 («conditional_rule.pathless-cone-paracompact» (X :=
    ((TopologyByExample.Mysior) × (TopologyByExample.NaturalsContinuumPower))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : T0Space (sp56) :=
  propLogic138 _ _ _ fact1 Shared02.fact1115 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : T1Space (sp56) :=
  propLogic138 _ _ _ fact4 Shared02.fact1105 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : T2Space (sp56) :=
  propLogic138 _ _ _ fact3 Shared02.fact1097 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(T25Space (sp56)) :=
  propLogic100 _ _ _ fact7 («conditional_rule.sum-urysohn» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp56)) :=
  propLogic100 _ _ _ fact11 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(RegularSpace (sp56)) :=
  propLogic100 _ _ _ fact13 («conditional_rule.sum-regular» (X := (TopologyByExample.MisraE0)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1102 : ¬(CompletelyRegularSpace (sp56)) :=
  propLogic100 _ _ _ fact15 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : ¬(NormalSpace (sp56)) :=
  propLogic100 _ _ _ fact20 («conditional_rule.sum-normal» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : ¬(CompletelyNormalSpace (sp56)) :=
  propLogic100 _ _ _ fact22 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(PerfectlyNormalSpace (sp56)) :=
  propLogic100 _ _ _ fact24 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

private theorem condition1106 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h2303 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h2303

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(PreconnectedSpace (sp56)) :=
  have _h2302 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h2304 : Nonempty TopologyByExample.RudinDowker.Space := condition1106
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(TopologyByExample.PathPreconnectedSpace (sp56)) :=
  have _h2307 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h2308 : Nonempty TopologyByExample.RudinDowker.Space := condition1106
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(TopologyByExample.ArcConnectedSpace (sp56)) :=
  propLogic0 _ _ fact1108 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(LocallyConnectedSpace (sp56)) :=
  propLogic100 _ _ _ fact37 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(LocallyPathConnectedSpace (sp56)) :=
  propLogic100 _ _ _ fact39 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : ¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.MisraE0)
    :=
  propLogic39 _ _ _ fact0 fact36 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp56)) :=
  propLogic100 _ _ _ fact1112 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : ¬(TopologyByExample.BiconnectedSpace (sp56)) :=
  propLogic0 _ _ fact1107 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : ¬(TopologyByExample.HasDispersionPoint (sp56)) :=
  propLogic1 _ _ fact1114 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp56)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(TopologyByExample.StronglyConnectedSpace (sp56)) :=
  have _h2325 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h2326 : Nonempty TopologyByExample.RudinDowker.Space := condition1106
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : TopologyByExample.TotallyPathDisconnectedSpace (sp56) :=
  propLogic138 _ _ _ fact979 Shared02.fact1121 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : TotallyDisconnectedSpace (sp56) :=
  propLogic138 _ _ _ fact34 Shared02.fact1130 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : ¬(TotallySeparatedSpace (sp56)) :=
  propLogic100 _ _ _ fact48 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : ¬(ZeroDimensionalSpace (sp56)) :=
  propLogic100 _ _ _ fact50 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(TopologyByExample.ScatteredSpace (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(DiscreteTopology (sp56)) :=
  propLogic100 _ _ _ fact36 («conditional_rule.sum-discrete» (X := (TopologyByExample.MisraE0)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologicalSpace.MetrizableSpace (sp56)) :=
  propLogic100 _ _ _ fact54 («conditional_rule.sum-metrizable» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp56)) :=
  propLogic100 _ _ _ fact56 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TopologyByExample.CountablyMetacompactSpace (sp56)) :=
  propLogic97 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(CompactSpace (sp56)) :=
  propLogic100 _ _ _ fact60 («conditional_rule.sum-compact» (X := (TopologyByExample.MisraE0)) (Y
    := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(ParacompactSpace (sp56)) :=
  propLogic100 _ _ _ fact62 («conditional_rule.sum-paracompact» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.RudinDowker.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(T0Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(T1Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(T2Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(T25Space (sp60)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact625 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : RegularSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact704 Shared02.fact670 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : CompletelyRegularSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact681 Shared02.fact658 («conditional_rule.sum-completely-regular»
    (X := (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : ¬(NormalSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact655 («conditional_rule.sum-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(CompletelyNormalSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact656 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact669 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : ¬(PreconnectedSpace (sp60)) :=
  have _h2371 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h2372 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h2375 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h2376 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact1139 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : ¬(LocallyConnectedSpace (sp60)) :=
  propLogic93 _ _ _ fact85 («conditional_rule.sum-locally-connected» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic93 _ _ _ fact87 («conditional_rule.sum-locally-path-connected» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared01.fact426 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic0 _ _ fact1138 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic1 _ _ fact1144 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h2391 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h2392 : Nonempty TopologyByExample.NaturalsContinuumPower := condition64
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact661 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ZeroDimensionalSpace (sp60) :=
  propLogic137 _ _ _ Shared03.fact680 Shared02.fact657 («conditional_rule.sum-zero-dimensional» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(DiscreteTopology (sp60)) :=
  propLogic68 _ _ _ Shared03.fact656 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact637 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic68 _ _ _ Shared03.fact600 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : ¬(TopologyByExample.CountablyMetacompactSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact659 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1156 : ¬(CompactSpace (sp60)) :=
  propLogic93 _ _ _ fact103 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : ¬(ParacompactSpace (sp60)) :=
  propLogic93 _ _ _ Shared02.fact668 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.NaturalsContinuumPower) :=
  propLogic0 _ _ fact78 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.NaturalsContinuumPower) :=
  propLogic1 _ _ fact1158 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.NaturalsContinuumPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : ¬(NormalSpace (sp59)) :=
  propLogic100 _ _ _ fact20 («conditional_rule.sum-normal» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.SolomonScattered)))

private theorem condition1161 : Nonempty TopologyByExample.SolomonScattered := by
  have h2424 : Nonempty TopologyByExample.SolomonScattered := inferInstance
  exact h2424

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1162 : ¬(PreconnectedSpace (sp59)) :=
  have _h2423 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h2425 : Nonempty TopologyByExample.SolomonScattered := condition1161
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1163 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h2428 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h2429 : Nonempty TopologyByExample.SolomonScattered := condition1161
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.MisraE0)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1164 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact1163 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1165 : ¬(LocallyPathConnectedSpace (sp59)) :=
  propLogic100 _ _ _ fact39 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1166 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic100 _ _ _ fact1112 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1167 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic0 _ _ fact1162 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1168 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic1 _ _ fact1167 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1169 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h2442 : Nonempty TopologyByExample.MisraE0 := condition8
  have _h2443 : Nonempty TopologyByExample.SolomonScattered := condition1161
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1170 : TotallyDisconnectedSpace (sp59) :=
  propLogic138 _ _ _ fact34 Shared03.fact1126 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1171 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic100 _ _ _ fact48 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1172 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic100 _ _ _ fact50 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1173 : TopologyByExample.ScatteredSpace (sp59) :=
  propLogic138 _ _ _ fact0 Shared03.fact1115 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1174 : ¬(DiscreteTopology (sp59)) :=
  propLogic100 _ _ _ fact36 («conditional_rule.sum-discrete» (X := (TopologyByExample.MisraE0)) (Y
    := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1175 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic100 _ _ _ fact54 («conditional_rule.sum-metrizable» (X := (TopologyByExample.MisraE0))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1176 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic100 _ _ _ fact56 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.MisraE0)) (Y := (TopologyByExample.SolomonScattered)))

private theorem fact1177 : TopologyByExample.HasClosedPoint TopologyByExample.Mysior :=
  have _h2461 : Nonempty TopologyByExample.Mysior := condition520
  propLogic3 _ _ Shared03.fact993 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1178 : ¬(T0Space (sp61)) :=
  propLogic47 _ _ fact1177 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1179 : ¬(T1Space (sp61)) :=
  propLogic1 _ _ fact1178 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1180 : ¬(T2Space (sp61)) :=
  propLogic1 _ _ fact1179 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1181 : ¬(T25Space (sp61)) :=
  propLogic1 _ _ fact1180 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1182 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp61)) :=
  propLogic0 _ _ fact1181 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1183 : RegularSpace (sp61) :=
  propLogic45 _ _ _ fact1177 Shared03.fact991 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1184 : ¬(CompletelyRegularSpace (sp61)) :=
  propLogic44 _ _ _ fact1177 Shared03.fact973
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1185 : ¬(NormalSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared03.fact970 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1186 : ¬(CompletelyNormalSpace (sp61)) :=
  propLogic44 _ _ _ fact1177 Shared03.fact971
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1187 : ¬(PerfectlyNormalSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared03.fact964
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1188 : ¬(PreconnectedSpace (sp61)) :=
  propLogic44 _ _ _ fact1177 Shared00.fact698 («conditional_rule.indiscrete-loop-blowup-connected»
    (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1189 : ¬(TopologyByExample.PathPreconnectedSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared00.fact707
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1190 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Mysior) :=
  propLogic0 _ _ Shared00.fact707 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected»
    (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1191 : ¬(TopologyByExample.ArcConnectedSpace (sp61)) :=
  propLogic44 _ _ _ fact1177 fact1190 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1192 : ¬(LocallyConnectedSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared03.fact982
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1193 : ¬(LocallyPathConnectedSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared00.fact703
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1194 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp61)) :=
  propLogic47 _ _ fact1177 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1195 : ¬(TopologyByExample.BiconnectedSpace (sp61)) :=
  propLogic24 _ _ fact1177 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1196 : ¬(TopologyByExample.HasDispersionPoint (sp61)) :=
  propLogic1 _ _ fact1195 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1197 : ¬(TopologyByExample.StronglyConnectedSpace (sp61)) :=
  propLogic47 _ _ fact1177 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1198 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp61)) :=
  propLogic47 _ _ fact1177 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1199 : ¬(TotallyDisconnectedSpace (sp61)) :=
  propLogic0 _ _ fact1198 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1200 : ¬(TotallySeparatedSpace (sp61)) :=
  propLogic1 _ _ fact1199 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1201 : ¬(ZeroDimensionalSpace (sp61)) :=
  propLogic47 _ _ fact1177 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1202 : ¬(TopologyByExample.ScatteredSpace (sp61)) :=
  propLogic0 _ _ fact1178 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp61)))

private theorem fact1203 : ¬(WeaklyLocallyCompactSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared03.fact960
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1204 : ¬(DiscreteTopology (sp61)) :=
  propLogic0 _ _ fact1203 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1205 : ¬(TopologicalSpace.MetrizableSpace (sp61)) :=
  propLogic0 _ _ fact1187 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1206 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp61)) :=
  propLogic0 _ _ fact1205 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp61)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1207 : TopologyByExample.CountablyMetacompactSpace (sp61) :=
  propLogic43 _ _ _ fact1177 Shared03.fact969
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1208 : ¬(CompactSpace (sp61)) :=
  propLogic44 _ _ _ fact1177 Shared03.fact961 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1209 : ¬(ParacompactSpace (sp61)) :=
  propLogic46 _ _ _ fact1177 Shared03.fact987
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1210 : T0Space (sp70) :=
  propLogic105 _ _ Shared03.fact998 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1211 : T0Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact998 fact1210 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1212 : T1Space (sp70) :=
  propLogic105 _ _ Shared03.fact993 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1213 : T1Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact993 fact1212 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1214 : T2Space (sp70) :=
  propLogic4 _ _ Shared03.fact954 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1215 : T2Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact954 fact1214 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1216 : T25Space (sp70) :=
  propLogic105 _ _ Shared03.fact1002 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1217 : T25Space (sp44) :=
  propLogic138 _ _ _ Shared03.fact1002 fact1216 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1218 : TopologyByExample.FunctionallyHausdorffSpace (sp70) :=
  propLogic105 _ _ Shared03.fact978 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1219 : TopologyByExample.FunctionallyHausdorffSpace (sp44) :=
  propLogic138 _ _ _ Shared03.fact978 fact1218 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1220 : RegularSpace (sp70) :=
  propLogic4 _ _ Shared03.fact991 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1221 : RegularSpace (sp44) :=
  propLogic138 _ _ _ Shared03.fact991 fact1220 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1222 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact973 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1223 : ¬(NormalSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact970 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1224 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact971 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1225 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact964 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

private theorem condition1226 : Nonempty (sp70) := by
  have h2560 : Nonempty (sp70) := inferInstance
  exact h2560

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1227 : ¬(PreconnectedSpace (sp44)) :=
  have _h2559 : Nonempty TopologyByExample.Mysior := condition520
  have _h2561 : Nonempty (sp70) := condition1226
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1228 : ¬(TopologyByExample.PathPreconnectedSpace (sp44)) :=
  have _h2564 : Nonempty TopologyByExample.Mysior := condition520
  have _h2565 : Nonempty (sp70) := condition1226
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1229 : ¬(TopologyByExample.ArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact1228 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1230 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact982 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1231 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact703 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1232 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact701 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1233 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic0 _ _ fact1227 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1234 : TopologyByExample.PathPreconnectedSpace (sp70) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1235 : ¬(TopologyByExample.BiconnectedSpace (sp70)) :=
  have _h2584 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X := (TopologyByExample.Mysior)))

private theorem fact1236 : ¬(Subsingleton (sp70)) :=
  propLogic1 _ _ fact1235 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1237 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp70)) :=
  propLogic48 _ _ _ fact1234 fact1236 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1238 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact1237 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1239 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic12 _ _ _ fact1213 fact1238 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1240 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h2591 : Nonempty TopologyByExample.Mysior := condition520
  have _h2592 : Nonempty (sp70) := condition1226
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.Mysior)) (Y
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1241 : PreconnectedSpace (sp70) :=
  propLogic3 _ _ fact1234 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1242 : ¬(TopologicalSpace.MetrizableSpace (sp70)) :=
  propLogic32 _ _ Shared00.fact687 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1243 : ¬(DiscreteTopology (sp70)) :=
  propLogic0 _ _ fact1242 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1244 : ¬(TotallyDisconnectedSpace (sp70)) :=
  propLogic9 _ _ _ fact1241 fact1243 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1245 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic97 _ _ _ fact1244 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1246 : ¬(TotallySeparatedSpace (sp70)) :=
  propLogic1 _ _ fact1244 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1247 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic97 _ _ _ fact1246 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1248 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact715 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1249 : ¬(TopologyByExample.ScatteredSpace (sp70)) :=
  have _h2612 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1250 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic97 _ _ _ fact1249 («conditional_rule.sum-scattered» (X := (TopologyByExample.Mysior)) (Y
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1251 : ¬(DiscreteTopology (sp44)) :=
  propLogic100 _ _ _ Shared03.fact981 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1252 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact687 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1253 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic100 _ _ _ Shared00.fact688 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1254 : TopologyByExample.CountablyMetacompactSpace (sp70) :=
  propLogic105 _ _ Shared03.fact969 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1255 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic138 _ _ _ Shared03.fact969 fact1254 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1256 : ¬(CompactSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact961 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1257 : ¬(ParacompactSpace (sp44)) :=
  propLogic100 _ _ _ Shared03.fact987 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.Mysior)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1258 : Nonempty TopologyByExample.MADPsiSpace := by
  have h2631 : Nonempty TopologyByExample.MADPsiSpace := inferInstance
  exact h2631

private theorem fact1259 : TopologyByExample.HasClosedPoint TopologyByExample.MADPsiSpace :=
  have _h2632 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic3 _ _ Shared02.fact645 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point»
    (X := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1260 : ¬(T0Space (sp55)) :=
  propLogic47 _ _ fact1259 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1261 : ¬(T1Space (sp55)) :=
  propLogic1 _ _ fact1260 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1262 : ¬(T2Space (sp55)) :=
  propLogic1 _ _ fact1261 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1263 : ¬(T25Space (sp55)) :=
  propLogic1 _ _ fact1262 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1264 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic0 _ _ fact1263 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1265 : RegularSpace (sp55) :=
  propLogic45 _ _ _ fact1259 Shared02.fact644 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1266 : CompletelyRegularSpace (sp55) :=
  propLogic43 _ _ _ fact1259 Shared02.fact625
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1267 : ¬(NormalSpace (sp55)) :=
  propLogic46 _ _ _ fact1259 Shared02.fact622 («conditional_rule.indiscrete-loop-blowup-normal» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1268 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic44 _ _ _ fact1259 Shared02.fact623
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1269 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic46 _ _ _ fact1259 Shared02.fact618
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1270 : ¬(PreconnectedSpace TopologyByExample.MADPsiSpace) :=
  propLogic38 _ _ _ Shared02.fact646 Shared02.fact629 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1271 : ¬(PreconnectedSpace (sp55)) :=
  propLogic44 _ _ _ fact1259 fact1270 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1272 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.MADPsiSpace) :=
  propLogic1 _ _ fact1270 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1273 : ¬(TopologyByExample.PathPreconnectedSpace (sp55)) :=
  propLogic46 _ _ _ fact1259 fact1272 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.MADPsiSpace)))

private theorem fact1274 : ¬(Subsingleton TopologyByExample.MADPsiSpace) :=
  propLogic1 _ _ Shared02.fact629 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1275 : ¬(TopologyByExample.ArcConnectedSpace TopologyByExample.MADPsiSpace) :=
  propLogic8 _ _ _ Shared02.fact636 fact1274 (fun _ _ ↦
    «conditional_rule.arc-connected-scattered-implies-subsingleton» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1276 : ¬(TopologyByExample.ArcConnectedSpace (sp55)) :=
  propLogic44 _ _ _ fact1259 fact1275 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1277 : ¬(LocallyConnectedSpace (sp55)) :=
  propLogic46 _ _ _ fact1259 Shared02.fact640
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1278 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic46 _ _ _ fact1259 Shared02.fact641
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1279 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic47 _ _ fact1259 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1280 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  propLogic24 _ _ fact1259 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1281 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact1280 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1282 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  propLogic47 _ _ fact1259 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1283 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic47 _ _ fact1259 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1284 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic0 _ _ fact1283 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1285 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic1 _ _ fact1284 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1286 : ¬(ZeroDimensionalSpace (sp55)) :=
  propLogic47 _ _ fact1259 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1287 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  propLogic0 _ _ fact1260 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1288 : ¬(DiscreteTopology (sp55)) :=
  propLogic0 _ _ fact1277 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1289 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic0 _ _ fact1269 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1290 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic0 _ _ fact1289 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1291 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic43 _ _ _ fact1259 Shared02.fact621
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1292 : ¬(CompactSpace (sp55)) :=
  propLogic44 _ _ _ fact1259 Shared02.fact616 («conditional_rule.indiscrete-loop-blowup-compact» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1293 : ¬(ParacompactSpace (sp55)) :=
  propLogic46 _ _ _ fact1259 Shared02.fact642
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1294 : T0Space (sp74) :=
  propLogic137 _ _ _ Shared01.fact1119 Shared02.fact637 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1295 : T1Space (sp74) :=
  propLogic137 _ _ _ Shared01.fact1105 Shared02.fact645 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1296 : T2Space (sp74) :=
  propLogic137 _ _ _ Shared01.fact1104 Shared02.fact630 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1297 : T25Space (sp74) :=
  propLogic137 _ _ _ Shared01.fact1123 Shared02.fact649 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1298 : TopologyByExample.FunctionallyHausdorffSpace (sp74) :=
  propLogic137 _ _ _ Shared01.fact1103 Shared02.fact638
    («conditional_rule.sum-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1299 : RegularSpace (sp74) :=
  propLogic137 _ _ _ Shared01.fact1091 Shared02.fact644 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1300 : CompletelyRegularSpace (sp74) :=
  propLogic137 _ _ _ Shared01.fact1092 Shared02.fact625 («conditional_rule.sum-completely-regular»
    (X := (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1301 : ¬(NormalSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact622 («conditional_rule.sum-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1302 : ¬(CompletelyNormalSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact623 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1303 : ¬(PerfectlyNormalSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact618 («conditional_rule.sum-perfectly-normal» (X := (unitInterval))
    (Y := (TopologyByExample.MADPsiSpace)))

private theorem condition1304 : Nonempty unitInterval := by
  have h2722 : Nonempty unitInterval := inferInstance
  exact h2722

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1305 : ¬(PreconnectedSpace (sp74)) :=
  have _h2723 : Nonempty unitInterval := condition1304
  have _h2724 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1306 : ¬(TopologyByExample.PathPreconnectedSpace (sp74)) :=
  have _h2727 : Nonempty unitInterval := condition1304
  have _h2728 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1307 : ¬(TopologyByExample.ArcConnectedSpace (sp74)) :=
  propLogic0 _ _ fact1306 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1308 : ¬(LocallyConnectedSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact640 («conditional_rule.sum-locally-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1309 : ¬(LocallyPathConnectedSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact641 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1310 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact639 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1311 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic0 _ _ fact1305 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1312 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  propLogic68 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1313 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic12 _ _ _ fact1295 fact1312 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1314 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  have _h2745 : Nonempty unitInterval := condition1304
  have _h2746 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1315 : ¬(TotallyDisconnectedSpace (sp74)) :=
  propLogic68 _ _ _ Shared01.fact1120 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1316 : ¬(TotallySeparatedSpace (sp74)) :=
  propLogic68 _ _ _ Shared01.fact1122 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1317 : ¬(ZeroDimensionalSpace (sp74)) :=
  propLogic68 _ _ _ Shared01.fact1124 («conditional_rule.sum-zero-dimensional» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1318 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  propLogic68 _ _ _ Shared01.fact1115 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1319 : ¬(DiscreteTopology (sp74)) :=
  propLogic93 _ _ _ Shared02.fact629 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1320 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact619 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1321 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact620 («conditional_rule.sum-completely-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1322 : TopologyByExample.CountablyMetacompactSpace (sp74) :=
  propLogic137 _ _ _ Shared01.fact1098 Shared02.fact621
    («conditional_rule.sum-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1323 : ¬(CompactSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact616 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1324 : ¬(ParacompactSpace (sp74)) :=
  propLogic93 _ _ _ Shared02.fact642 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1325 : ¬(T0Space (sp40)) :=
  propLogic47 _ _ Shared03.fact980 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1326 : ¬(T1Space (sp40)) :=
  propLogic1 _ _ fact1325 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1327 : ¬(T2Space (sp40)) :=
  propLogic1 _ _ fact1326 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1328 : ¬(T25Space (sp40)) :=
  propLogic1 _ _ fact1327 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1329 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic0 _ _ fact1328 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1330 : RegularSpace (sp40) :=
  propLogic45 _ _ _ Shared03.fact980 Shared03.fact992
    («conditional_rule.indiscrete-loop-blowup-regular» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1331 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic44 _ _ _ Shared03.fact980 Shared03.fact974
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1332 : ¬(NormalSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact986
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1333 : ¬(CompletelyNormalSpace (sp40)) :=
  propLogic44 _ _ _ Shared03.fact980 Shared03.fact972
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1334 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact965
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1335 : PreconnectedSpace (sp40) :=
  propLogic43 _ _ _ Shared03.fact980 Shared03.fact975
    («conditional_rule.indiscrete-loop-blowup-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1336 : ¬(TopologyByExample.PathPreconnectedSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact958
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1337 : ¬(TopologyByExample.ArcConnectedSpace (sp40)) :=
  propLogic44 _ _ _ Shared03.fact980 Shared03.fact959
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1338 : ¬(LocallyConnectedSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact983
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1339 : ¬(LocallyPathConnectedSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact984
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1340 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact980
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1341 : ¬(TopologyByExample.BiconnectedSpace (sp40)) :=
  propLogic24 _ _ Shared03.fact980 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1342 : ¬(TopologyByExample.HasDispersionPoint (sp40)) :=
  propLogic1 _ _ fact1341 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1343 : ¬(TopologyByExample.StronglyConnectedSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact980
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1344 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact980
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1345 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic0 _ _ fact1344 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1346 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic1 _ _ fact1345 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1347 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic47 _ _ Shared03.fact980 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1348 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic0 _ _ fact1325 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp40)))

private theorem fact1349 : ¬(WeaklyLocallyCompactSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact976
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1350 : ¬(DiscreteTopology (sp40)) :=
  propLogic0 _ _ fact1349 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1351 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic0 _ _ fact1334 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1352 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic0 _ _ fact1351 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1353 : TopologyByExample.CountablyMetacompactSpace (sp69) :=
  propLogic18 _ _ Shared03.fact969 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1354 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic43 _ _ _ Shared03.fact980 fact1353
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1355 : ¬(CompactSpace (sp40)) :=
  propLogic44 _ _ _ Shared03.fact980 Shared03.fact962
    («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1356 : ¬(ParacompactSpace (sp40)) :=
  propLogic46 _ _ _ Shared03.fact980 Shared03.fact988
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1357 : T0Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1119 Shared03.fact999
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1358 : T1Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1105 Shared03.fact994
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1359 : T2Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1104 Shared03.fact1000
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1360 : T25Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1123 Shared03.fact1003
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1361 : TopologyByExample.FunctionallyHausdorffSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1103 Shared03.fact979
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1362 : RegularSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1091 Shared03.fact992
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1363 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact974
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1364 : ¬(NormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact986
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1365 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact972
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1366 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact965
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1367 : PreconnectedSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1094 Shared03.fact975
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1368 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact958
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1369 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact959
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1370 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact983
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1371 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact984
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1372 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact985
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1373 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1374 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic12 _ _ _ fact1358 fact1373 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1375 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic12 _ _ _ fact1358 fact1373 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1376 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact997
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1377 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact995
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1378 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact1001
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1379 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact1004
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1380 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact996
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1381 : ¬(DiscreteTopology (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact977
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1382 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact966
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1383 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact967
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1384 : TopologyByExample.CountablyMetacompactSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared01.fact1098 fact1353
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1385 : ¬(CompactSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact962
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1386 : ¬(ParacompactSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact980 Shared03.fact988
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y := (sp69)))

private theorem fact1387 : TopologyByExample.HasClosedPoint (sp65) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1388 : ¬(T0Space (sp37)) :=
  propLogic47 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1389 : ¬(T1Space (sp37)) :=
  propLogic1 _ _ fact1388 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1390 : TopologyByExample.PathPreconnectedSpace (sp65) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1391 : TopologyByExample.PathPreconnectedSpace (sp37) :=
  propLogic45 _ _ _ fact1387 fact1390 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1392 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic24 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1393 : ¬(T2Space (sp37)) :=
  propLogic10 _ _ _ fact1391 fact1392 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1394 : ¬(T25Space (sp37)) :=
  propLogic1 _ _ fact1393 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1395 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic0 _ _ fact1394 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1396 : RegularSpace (sp65) :=
  propLogic4 _ _ Shared02.fact644 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1397 : RegularSpace (sp37) :=
  propLogic45 _ _ _ fact1387 fact1396 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1398 : CompletelyRegularSpace (sp65) :=
  propLogic105 _ _ Shared02.fact625 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1399 : CompletelyRegularSpace (sp37) :=
  propLogic43 _ _ _ fact1387 fact1398 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1400 : ¬(NormalSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact622 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1401 : ¬(NormalSpace (sp37)) :=
  propLogic46 _ _ _ fact1387 fact1400 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1402 : ¬(CompletelyNormalSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact623 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1403 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic44 _ _ _ fact1387 fact1402 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1404 : ¬(PerfectlyNormalSpace (sp65)) :=
  propLogic13 _ _ Shared02.fact618 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1405 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic46 _ _ _ fact1387 fact1404 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1406 : PreconnectedSpace (sp65) :=
  propLogic3 _ _ fact1390 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1407 : PreconnectedSpace (sp37) :=
  propLogic43 _ _ _ fact1387 fact1406 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1408 : ¬(LocallyConnectedSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact640 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1409 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic46 _ _ _ fact1387 fact1408 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1410 : ¬(LocallyPathConnectedSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact641
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1411 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic46 _ _ _ fact1387 fact1410
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1412 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic47 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1413 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic24 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1414 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact1413 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1415 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  propLogic47 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1416 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic47 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1417 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic0 _ _ fact1416 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1418 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic1 _ _ fact1393 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1419 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic47 _ _ fact1387 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1420 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic0 _ _ fact1388 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp37)))

private theorem fact1421 : ¬(WeaklyLocallyCompactSpace (sp65)) :=
  propLogic107 _ _ Shared02.fact616 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact1422 : ¬(WeaklyLocallyCompactSpace (sp37)) :=
  propLogic46 _ _ _ fact1387 fact1421
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1423 : ¬(DiscreteTopology (sp37)) :=
  propLogic0 _ _ fact1422 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1424 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic0 _ _ fact1405 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1425 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic0 _ _ fact1424 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1426 : TopologyByExample.CountablyMetacompactSpace (sp65) :=
  propLogic105 _ _ Shared02.fact621 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1427 : TopologyByExample.CountablyMetacompactSpace (sp37) :=
  propLogic43 _ _ _ fact1387 fact1426
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1428 : ¬(CompactSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact616 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1429 : ¬(CompactSpace (sp37)) :=
  propLogic44 _ _ _ fact1387 fact1428 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1430 : ¬(ParacompactSpace (sp65)) :=
  propLogic13 _ _ Shared02.fact642 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1431 : ¬(ParacompactSpace (sp37)) :=
  propLogic46 _ _ _ fact1387 fact1430 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp65)))

private theorem fact1432 : TopologyByExample.HasClosedPoint (sp70) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1433 : ¬(T0Space (sp41)) :=
  propLogic47 _ _ fact1432 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1434 : ¬(T1Space (sp41)) :=
  propLogic1 _ _ fact1433 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1435 : ¬(T2Space (sp41)) :=
  propLogic1 _ _ fact1434 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1436 : ¬(T25Space (sp41)) :=
  propLogic1 _ _ fact1435 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1437 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic0 _ _ fact1436 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1438 : RegularSpace (sp41) :=
  propLogic45 _ _ _ fact1432 fact1220 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1439 : ¬(CompletelyRegularSpace (sp70)) :=
  propLogic107 _ _ Shared03.fact973 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1440 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic44 _ _ _ fact1432 fact1439 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1441 : ¬(NormalSpace (sp70)) :=
  propLogic32 _ _ Shared03.fact970 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1442 : ¬(NormalSpace (sp41)) :=
  propLogic46 _ _ _ fact1432 fact1441 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1443 : ¬(CompletelyNormalSpace (sp70)) :=
  propLogic32 _ _ Shared03.fact971 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1444 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic44 _ _ _ fact1432 fact1443 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1445 : ¬(PerfectlyNormalSpace (sp70)) :=
  propLogic13 _ _ Shared03.fact964 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1446 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic46 _ _ _ fact1432 fact1445 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1447 : PreconnectedSpace (sp41) :=
  propLogic43 _ _ _ fact1432 fact1241 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1448 : TopologyByExample.PathPreconnectedSpace (sp41) :=
  propLogic45 _ _ _ fact1432 fact1234 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1449 : TopologyByExample.ArcConnectedSpace (sp70) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1450 : TopologyByExample.ArcConnectedSpace (sp41) :=
  propLogic43 _ _ _ fact1432 fact1449 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1451 : ¬(LocallyConnectedSpace (sp70)) :=
  propLogic32 _ _ Shared03.fact982 («conditional_rule.uniform-cone-locally-connected-reflection» (X
    := (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1452 : ¬(LocallyConnectedSpace (sp41)) :=
  propLogic46 _ _ _ fact1432 fact1451 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1453 : ¬(LocallyPathConnectedSpace (sp70)) :=
  propLogic32 _ _ Shared00.fact703
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1454 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic46 _ _ _ fact1432 fact1453
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1455 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic47 _ _ fact1432 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1456 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic24 _ _ fact1432 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1457 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact1456 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1458 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic47 _ _ fact1432 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1459 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic47 _ _ fact1432 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1460 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic0 _ _ fact1459 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1461 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic1 _ _ fact1460 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1462 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic47 _ _ fact1432 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1463 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic0 _ _ fact1433 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp41)))

private theorem fact1464 : ¬(WeaklyLocallyCompactSpace (sp70)) :=
  propLogic107 _ _ Shared03.fact961 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.Mysior)))

private theorem fact1465 : ¬(WeaklyLocallyCompactSpace (sp41)) :=
  propLogic46 _ _ _ fact1432 fact1464
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1466 : ¬(DiscreteTopology (sp41)) :=
  propLogic0 _ _ fact1465 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1467 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic0 _ _ fact1446 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1468 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic0 _ _ fact1467 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1469 : TopologyByExample.CountablyMetacompactSpace (sp41) :=
  propLogic43 _ _ _ fact1432 fact1254
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1470 : ¬(CompactSpace (sp70)) :=
  propLogic32 _ _ Shared03.fact961 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1471 : ¬(CompactSpace (sp41)) :=
  propLogic44 _ _ _ fact1432 fact1470 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1472 : ¬(ParacompactSpace (sp70)) :=
  propLogic13 _ _ Shared03.fact987 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1473 : ¬(ParacompactSpace (sp41)) :=
  propLogic46 _ _ _ fact1432 fact1472 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1474 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp70)) :=
  propLogic0 _ _ fact1453 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1475 : ¬(TopologyByExample.HasDispersionPoint (sp70)) :=
  propLogic1 _ _ fact1235 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1476 : ¬(TopologyByExample.StronglyConnectedSpace (sp70)) :=
  have _h3071 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1477 : ¬(ZeroDimensionalSpace (sp70)) :=
  have _h3074 : Nonempty TopologyByExample.Mysior := condition520
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1478 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp70)) :=
  propLogic32 _ _ Shared00.fact688
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.Mysior)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1479 : T0Space (sp65) :=
  propLogic105 _ _ Shared02.fact637 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1480 : T1Space (sp65) :=
  propLogic105 _ _ Shared02.fact645 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1481 : T2Space (sp65) :=
  propLogic4 _ _ Shared02.fact630 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1482 : T25Space (sp65) :=
  propLogic105 _ _ Shared02.fact649 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1483 : TopologyByExample.FunctionallyHausdorffSpace (sp65) :=
  propLogic105 _ _ Shared02.fact638 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1484 : TopologyByExample.ArcConnectedSpace (sp65) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1485 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp65)) :=
  propLogic0 _ _ fact1410 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1486 : ¬(TopologyByExample.BiconnectedSpace (sp65)) :=
  have _h3093 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1487 : ¬(TopologyByExample.HasDispersionPoint (sp65)) :=
  propLogic1 _ _ fact1486 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1488 : ¬(TopologyByExample.StronglyConnectedSpace (sp65)) :=
  have _h3098 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact1489 : ¬(Subsingleton (sp65)) :=
  propLogic1 _ _ fact1486 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1490 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp65)) :=
  propLogic48 _ _ _ fact1390 fact1489 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1491 : ¬(TopologicalSpace.MetrizableSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact619 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1492 : ¬(DiscreteTopology (sp65)) :=
  propLogic0 _ _ fact1491 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1493 : ¬(TotallyDisconnectedSpace (sp65)) :=
  propLogic9 _ _ _ fact1406 fact1492 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1494 : ¬(TotallySeparatedSpace (sp65)) :=
  propLogic1 _ _ fact1493 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp65)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1495 : ¬(ZeroDimensionalSpace (sp65)) :=
  have _h3113 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1496 : ¬(TopologyByExample.ScatteredSpace (sp65)) :=
  have _h3116 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1497 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp65)) :=
  propLogic32 _ _ Shared02.fact620
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1498 : ¬(T0Space (sp31)) :=
  propLogic97 _ _ _ Shared00.fact382 («conditional_rule.sum-t0» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1499 : ¬(T1Space (sp31)) :=
  propLogic97 _ _ _ Shared00.fact385 («conditional_rule.sum-t1» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1500 : ¬(T2Space (sp31)) :=
  propLogic97 _ _ _ Shared00.fact374 («conditional_rule.sum-t2» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1501 : ¬(T25Space (sp31)) :=
  propLogic97 _ _ _ Shared00.fact375 («conditional_rule.sum-urysohn» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1502 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact376 («conditional_rule.sum-functionally-hausdorff» (X := (sp76))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1503 : RegularSpace (sp31) :=
  propLogic138 _ _ _ Shared02.fact506 Shared00.fact381 («conditional_rule.sum-regular» (X :=
    (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1504 : CompletelyRegularSpace (sp31) :=
  propLogic138 _ _ _ Shared02.fact488 Shared00.fact362 («conditional_rule.sum-completely-regular»
    (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1505 : NormalSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact468 Shared00.fact378 («conditional_rule.sum-normal» (X := (sp76))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1506 : CompletelyNormalSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact429 Shared00.fact358 («conditional_rule.sum-completely-normal» (X
    := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1507 : ¬(PerfectlyNormalSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact354 («conditional_rule.sum-perfectly-normal» (X := (sp76)) (Y :=
    (sp57)))

private theorem condition1508 : Nonempty (sp57) := by
  have h3142 : Nonempty (sp57) := inferInstance
  exact h3142

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1509 : ¬(PreconnectedSpace (sp31)) :=
  have _h3141 : Nonempty (sp76) := condition705
  have _h3143 : Nonempty (sp57) := condition1508
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1510 : ¬(TopologyByExample.PathPreconnectedSpace (sp31)) :=
  have _h3146 : Nonempty (sp76) := condition705
  have _h3147 : Nonempty (sp57) := condition1508
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1511 : ¬(TopologyByExample.ArcConnectedSpace (sp31)) :=
  propLogic0 _ _ fact1510 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1512 : LocallyConnectedSpace (sp57) :=
  propLogic45 _ _ _ Shared03.fact413 Shared03.fact420
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1513 : LocallyConnectedSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact417 fact1512 («conditional_rule.sum-locally-connected» (X :=
    (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1514 : ¬(LocallyPathConnectedSpace (sp31)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X := (sp76))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1515 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact373 («conditional_rule.sum-locally-arc-connected» (X := (sp76)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1516 : ¬(TopologyByExample.BiconnectedSpace (sp31)) :=
  propLogic0 _ _ fact1509 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1517 : ¬(TopologyByExample.HasDispersionPoint (sp31)) :=
  propLogic8 _ _ _ fact1513 fact1510 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp31)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1518 : ¬(TopologyByExample.StronglyConnectedSpace (sp31)) :=
  have _h3164 : Nonempty (sp76) := condition705
  have _h3165 : Nonempty (sp57) := condition1508
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1519 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact386 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1520 : ¬(TotallyDisconnectedSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact387 («conditional_rule.sum-totally-disconnected» (X := (sp76)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1521 : ¬(TotallySeparatedSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact388 («conditional_rule.sum-totally-separated» (X := (sp76)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1522 : ¬(ZeroDimensionalSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact369 («conditional_rule.sum-zero-dimensional» (X := (sp76)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1523 : ¬(TopologyByExample.ScatteredSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact383 («conditional_rule.sum-scattered» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1524 : ¬(DiscreteTopology (sp31)) :=
  propLogic97 _ _ _ Shared00.fact370 («conditional_rule.sum-discrete» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1525 : ¬(TopologicalSpace.MetrizableSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact355 («conditional_rule.sum-metrizable» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1526 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact356 («conditional_rule.sum-completely-metrizable» (X := (sp76)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1527 : TopologyByExample.CountablyMetacompactSpace (sp31) :=
  propLogic138 _ _ _ Shared03.fact445 Shared00.fact368
    («conditional_rule.sum-countably-metacompact» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1528 : ¬(CompactSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact353 («conditional_rule.sum-compact» (X := (sp76)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1529 : ¬(ParacompactSpace (sp31)) :=
  propLogic97 _ _ _ Shared00.fact380 («conditional_rule.sum-paracompact» (X := (sp76)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1530 : T0Space (sp54) :=
  propLogic138 _ _ _ Shared03.fact941 Shared00.fact133 («conditional_rule.sum-t0» (X := (sp76)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1531 : T1Space (sp54) :=
  propLogic138 _ _ _ Shared00.fact657 Shared03.fact411 («conditional_rule.sum-t1» (X := (sp76)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1532 : T2Space (sp54) :=
  propLogic138 _ _ _ Shared01.fact890 Shared03.fact410 («conditional_rule.sum-t2» (X := (sp76)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1533 : T25Space (sp54) :=
  propLogic138 _ _ _ Shared00.fact666 Shared00.fact682 («conditional_rule.sum-urysohn» (X :=
    (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1534 : TopologyByExample.FunctionallyHausdorffSpace (sp54) :=
  propLogic138 _ _ _ Shared00.fact636 Shared00.fact673
    («conditional_rule.sum-functionally-hausdorff» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1535 : RegularSpace (sp54) :=
  propLogic138 _ _ _ Shared02.fact506 Shared02.fact921 («conditional_rule.sum-regular» (X :=
    (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1536 : CompletelyRegularSpace (sp54) :=
  propLogic138 _ _ _ Shared02.fact488 Shared02.fact922 («conditional_rule.sum-completely-regular»
    (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1537 : NormalSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact468 Shared03.fact469 («conditional_rule.sum-normal» (X := (sp76))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1538 : CompletelyNormalSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact429 Shared03.fact430 («conditional_rule.sum-completely-normal» (X
    := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1539 : ¬(PerfectlyNormalSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact464 («conditional_rule.sum-perfectly-normal» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

private theorem condition1540 : Nonempty TopologyByExample.LongLine := by
  have h3211 : Nonempty TopologyByExample.LongLine := inferInstance
  exact h3211

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1541 : ¬(PreconnectedSpace (sp54)) :=
  have _h3210 : Nonempty (sp76) := condition705
  have _h3212 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1542 : ¬(TopologyByExample.PathPreconnectedSpace (sp54)) :=
  have _h3215 : Nonempty (sp76) := condition705
  have _h3216 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1543 : ¬(TopologyByExample.ArcConnectedSpace (sp54)) :=
  propLogic0 _ _ fact1542 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1544 : LocallyConnectedSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact417 Shared03.fact420 («conditional_rule.sum-locally-connected» (X
    := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1545 : ¬(LocallyPathConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact423 («conditional_rule.sum-locally-path-connected» (X := (sp76))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1546 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact923 («conditional_rule.sum-locally-arc-connected» (X := (sp76))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1547 : ¬(TopologyByExample.BiconnectedSpace (sp54)) :=
  propLogic0 _ _ fact1541 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1548 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared00.fact663 («conditional_rule.sum-totally-path-disconnected» (X :=
    (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1549 : ¬(TopologyByExample.HasDispersionPoint (sp54)) :=
  propLogic12 _ _ _ fact1531 fact1548 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp54)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1550 : ¬(TopologyByExample.StronglyConnectedSpace (sp54)) :=
  have _h3233 : Nonempty (sp76) := condition705
  have _h3234 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1551 : ¬(TotallyDisconnectedSpace (sp54)) :=
  propLogic100 _ _ _ Shared00.fact660 («conditional_rule.sum-totally-disconnected» (X := (sp76)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1552 : ¬(TotallySeparatedSpace (sp54)) :=
  propLogic100 _ _ _ Shared00.fact665 («conditional_rule.sum-totally-separated» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1553 : ¬(ZeroDimensionalSpace (sp54)) :=
  propLogic100 _ _ _ Shared00.fact669 («conditional_rule.sum-zero-dimensional» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1554 : ¬(TopologyByExample.ScatteredSpace (sp54)) :=
  propLogic100 _ _ _ Shared03.fact937 («conditional_rule.sum-scattered» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1555 : ¬(DiscreteTopology (sp54)) :=
  propLogic100 _ _ _ Shared00.fact632 («conditional_rule.sum-discrete» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1556 : ¬(TopologicalSpace.MetrizableSpace (sp54)) :=
  propLogic100 _ _ _ Shared00.fact645 («conditional_rule.sum-metrizable» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1557 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp54)) :=
  propLogic100 _ _ _ Shared00.fact617 («conditional_rule.sum-completely-metrizable» (X := (sp76))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1558 : TopologyByExample.CountablyMetacompactSpace (sp54) :=
  propLogic138 _ _ _ Shared03.fact445 Shared03.fact449
    («conditional_rule.sum-countably-metacompact» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1559 : ¬(CompactSpace (sp54)) :=
  propLogic97 _ _ _ Shared03.fact414 («conditional_rule.sum-compact» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1560 : ¬(ParacompactSpace (sp54)) :=
  propLogic97 _ _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1561 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LongLexicographicProduct := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1562 : T1Space TopologyByExample.LongLexicographicProduct :=
  propLogic3 _ _ fact1561 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.LongLexicographicProduct)))

private theorem condition1563 : Nonempty TopologyByExample.LongLexicographicProduct := by
  have h3260 : Nonempty TopologyByExample.LongLexicographicProduct := inferInstance
  exact h3260

private theorem fact1564 : TopologyByExample.HasClosedPoint
    TopologyByExample.LongLexicographicProduct :=
  have _h3261 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic3 _ _ fact1562 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1565 : ¬(T0Space (sp47)) :=
  propLogic47 _ _ fact1564 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1566 : ¬(T1Space (sp47)) :=
  propLogic1 _ _ fact1565 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1567 : ¬(T2Space (sp47)) :=
  propLogic1 _ _ fact1566 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1568 : ¬(T25Space (sp47)) :=
  propLogic1 _ _ fact1567 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1569 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic0 _ _ fact1568 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1570 : CompletelyRegularSpace TopologyByExample.LongLexicographicProduct :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1571 : RegularSpace TopologyByExample.LongLexicographicProduct :=
  propLogic4 _ _ fact1570 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1572 : RegularSpace (sp47) :=
  propLogic45 _ _ _ fact1564 fact1571 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1573 : CompletelyRegularSpace (sp47) :=
  propLogic43 _ _ _ fact1564 fact1570 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1574 : ¬(NormalSpace TopologyByExample.LongLexicographicProduct) :=
    TopologyByExample.LongLexicographicProduct.not_normalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1575 : ¬(NormalSpace (sp47)) :=
  propLogic46 _ _ _ fact1564 fact1574 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1576 : ¬(CompletelyNormalSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1574 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1577 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic44 _ _ _ fact1564 fact1576 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.LongLexicographicProduct)))

private theorem fact1578 : WeaklyLocallyCompactSpace TopologyByExample.LongLexicographicProduct :=
    TopologyByExample.LongLexicographicProduct.instWeaklyLocallyCompactSpace

private theorem fact1579 : ¬(FirstCountableTopology TopologyByExample.LongLexicographicProduct) :=
    TopologyByExample.LongLexicographicProduct.not_firstCountableTopology

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1580 : ¬(PerfectlyNormalSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic7 _ _ _ fact1578 fact1579 (fun _ _ ↦
    «conditional_rule.weakly-locally-compact-perfectly-normal-implies-first-countable» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1581 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic46 _ _ _ fact1564 fact1580 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1582 : PreconnectedSpace TopologyByExample.LongLexicographicProduct :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1583 : PreconnectedSpace (sp47) :=
  propLogic43 _ _ _ fact1564 fact1582 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1584 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.LongLexicographicProduct) :=
    TopologyByExample.LongLexicographicProduct.not_biconnectedSpace

private theorem fact1585 : ¬(Subsingleton TopologyByExample.LongLexicographicProduct) :=
  propLogic1 _ _ fact1584 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1586 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic2 _ _ _ fact1561 fact1585 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1587 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  propLogic46 _ _ _ fact1564 fact1586 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1588 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1586 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1589 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic44 _ _ _ fact1564 fact1588 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1590 : LocallyConnectedSpace TopologyByExample.LongLexicographicProduct :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1591 : LocallyConnectedSpace (sp47) :=
  propLogic45 _ _ _ fact1564 fact1590 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1592 : ¬(LocallyPathConnectedSpace TopologyByExample.LongLexicographicProduct)
    :=
  propLogic11 _ _ _ fact1582 fact1586 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1593 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic46 _ _ _ fact1564 fact1592
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1594 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic47 _ _ fact1564 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1595 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic24 _ _ fact1564 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1596 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact1595 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1597 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ fact1564 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1598 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ fact1564 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1599 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact1598 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1600 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact1599 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1601 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ fact1564 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1602 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ fact1565 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1603 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact1601 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1604 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact1581 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1605 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic8 _ _ _ fact1591 fact1593 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp47)))

private theorem fact1606 : SeqCompactSpace TopologyByExample.LongLexicographicProduct :=
    TopologyByExample.LongLexicographicProduct.instSeqCompactSpace

private theorem fact1607 : CountablyCompactSpace TopologyByExample.LongLexicographicProduct :=
  propLogic3 _ _ fact1606 (fun _ ↦
    «conditional_rule.sequentially-compact-implies-countably-compact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

private theorem fact1608 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.LongLexicographicProduct :=
  propLogic4 _ _ fact1607 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1609 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.LongLexicographicProduct :=
  propLogic3 _ _ fact1608 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1610 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic43 _ _ _ fact1564 fact1609
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1611 : ¬(ParacompactSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic39 _ _ _ fact1571 fact1574 (fun _ _ ↦
    «conditional_rule.paracompact-regular-implies-normal» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1612 : ¬(CompactSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1611 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1613 : ¬(CompactSpace (sp47)) :=
  propLogic44 _ _ _ fact1564 fact1612 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1614 : ¬(ParacompactSpace (sp47)) :=
  propLogic46 _ _ _ fact1564 fact1611 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1615 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LongLexicographicRay :=
    TopologyByExample.LongLexicographicRayProfile.totallyPathDisconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1616 : T1Space TopologyByExample.LongLexicographicRay :=
  propLogic3 _ _ fact1615 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.LongLexicographicRay)))

private theorem condition1617 : Nonempty TopologyByExample.LongLexicographicRay := by
  have h3350 : Nonempty TopologyByExample.LongLexicographicRay :=
    TopologyByExample.LongLexicographicRayProfile.nonempty
  exact h3350

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1618 : TopologyByExample.HasClosedPoint TopologyByExample.LongLexicographicRay
    :=
  have _h3351 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  propLogic3 _ _ fact1616 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1619 : ¬(T0Space (sp49)) :=
  propLogic47 _ _ fact1618 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1620 : ¬(T1Space (sp49)) :=
  propLogic1 _ _ fact1619 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1621 : ¬(T2Space (sp49)) :=
  propLogic1 _ _ fact1620 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1622 : ¬(T25Space (sp49)) :=
  propLogic1 _ _ fact1621 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1623 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp49)) :=
  propLogic0 _ _ fact1622 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp49)))

private theorem fact1624 : ∃ o : LinearOrder TopologyByExample.LongLexicographicRay,
    @OrderTopology TopologyByExample.LongLexicographicRay _ o.toPreorder :=
    TopologyByExample.LongLexicographicRayProfile.linearlyOrderable

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1625 : T2Space TopologyByExample.LongLexicographicRay := by
  infer_instance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1626 : WeaklyLocallyCompactSpace TopologyByExample.LongLexicographicRay :=
    TopologyByExample.LongLexicographicRayProfile.weaklyLocallyCompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1627 : RegularSpace TopologyByExample.LongLexicographicRay :=
  propLogic5 _ _ _ fact1625 fact1626 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1628 : RegularSpace (sp49) :=
  propLogic45 _ _ _ fact1618 fact1627 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1629 : CompletelyRegularSpace TopologyByExample.LongLexicographicRay :=
  propLogic5 _ _ _ fact1627 fact1626 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1630 : CompletelyRegularSpace (sp49) :=
  propLogic43 _ _ _ fact1618 fact1629 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1631 : CompletelyNormalSpace TopologyByExample.LongLexicographicRay := by
  infer_instance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1632 : NormalSpace TopologyByExample.LongLexicographicRay :=
  propLogic4 _ _ fact1631 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1633 : NormalSpace (sp49) :=
  propLogic45 _ _ _ fact1618 fact1632 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1634 : CompletelyNormalSpace (sp49) :=
  propLogic43 _ _ _ fact1618 fact1631 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1635 : ¬(PerfectlyNormalSpace TopologyByExample.LongLexicographicRay) :=
    TopologyByExample.LongLexicographicRayProfile.not_perfectlyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1636 : ¬(PerfectlyNormalSpace (sp49)) :=
  propLogic46 _ _ _ fact1618 fact1635 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1637 : PreconnectedSpace TopologyByExample.LongLexicographicRay :=
    TopologyByExample.LongLexicographicRayProfile.preconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1638 : PreconnectedSpace (sp49) :=
  propLogic43 _ _ _ fact1618 fact1637 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1639 : ¬(CompactSpace TopologyByExample.LongLexicographicRay) :=
    TopologyByExample.LongLexicographicRayProfile.not_compactSpace

private theorem fact1640 : ¬(Finite TopologyByExample.LongLexicographicRay) :=
  propLogic1 _ _ fact1639 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1641 : ¬(Subsingleton TopologyByExample.LongLexicographicRay) :=
  propLogic1 _ _ fact1640 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1642 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic2 _ _ _ fact1615 fact1641 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1643 : ¬(TopologyByExample.PathPreconnectedSpace (sp49)) :=
  propLogic46 _ _ _ fact1618 fact1642 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1644 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic0 _ _ fact1642 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1645 : ¬(TopologyByExample.ArcConnectedSpace (sp49)) :=
  propLogic44 _ _ _ fact1618 fact1644 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1646 : LocallyConnectedSpace TopologyByExample.LongLexicographicRay := by
  infer_instance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1647 : LocallyConnectedSpace (sp49) :=
  propLogic45 _ _ _ fact1618 fact1646 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1648 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic0 _ _ fact1635 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1649 : ¬(DiscreteTopology TopologyByExample.LongLexicographicRay) :=
  propLogic0 _ _ fact1648 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1650 : ¬(LocallyPathConnectedSpace TopologyByExample.LongLexicographicRay) :=
  propLogic7 _ _ _ fact1615 fact1649 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1651 : ¬(LocallyPathConnectedSpace (sp49)) :=
  propLogic46 _ _ _ fact1618 fact1650
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1652 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp49)) :=
  propLogic47 _ _ fact1618 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1653 : ¬(TopologyByExample.BiconnectedSpace (sp49)) :=
  propLogic24 _ _ fact1618 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1654 : ¬(TopologyByExample.HasDispersionPoint (sp49)) :=
  propLogic1 _ _ fact1653 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1655 : ¬(TopologyByExample.StronglyConnectedSpace (sp49)) :=
  propLogic47 _ _ fact1618 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1656 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp49)) :=
  propLogic47 _ _ fact1618 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1657 : ¬(TotallyDisconnectedSpace (sp49)) :=
  propLogic0 _ _ fact1656 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1658 : ¬(TotallySeparatedSpace (sp49)) :=
  propLogic1 _ _ fact1657 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1659 : ¬(ZeroDimensionalSpace (sp49)) :=
  propLogic47 _ _ fact1618 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1660 : ¬(TopologyByExample.ScatteredSpace (sp49)) :=
  propLogic0 _ _ fact1619 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1661 : ¬(DiscreteTopology (sp49)) :=
  propLogic0 _ _ fact1659 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1662 : ¬(TopologicalSpace.MetrizableSpace (sp49)) :=
  propLogic0 _ _ fact1636 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp49)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1663 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp49)) :=
  propLogic8 _ _ _ fact1647 fact1651 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp49)))

private theorem fact1664 : ∀ s : Set TopologyByExample.LongLexicographicRay, s.Countable →
    IsCompact (closure s) := TopologyByExample.LongLexicographicRayProfile.omegaBounded

private theorem fact1665 : CountablyCompactSpace TopologyByExample.LongLexicographicRay :=
  propLogic3 _ _ fact1664 (fun h1 ↦ «conditional_rule.omega-bounded-implies-countably-compact» (X
    := (TopologyByExample.LongLexicographicRay)) (h1 := h1))

private theorem fact1666 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.LongLexicographicRay :=
  propLogic4 _ _ fact1665 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1667 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.LongLexicographicRay :=
  propLogic3 _ _ fact1666 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1668 : TopologyByExample.CountablyMetacompactSpace (sp49) :=
  propLogic43 _ _ _ fact1618 fact1667
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1669 : ¬(CompactSpace (sp49)) :=
  propLogic44 _ _ _ fact1618 fact1639 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1670 : ¬(ParacompactSpace TopologyByExample.LongLexicographicRay) :=
  propLogic10 _ _ _ fact1665 fact1639 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1671 : ¬(ParacompactSpace (sp49)) :=
  propLogic46 _ _ _ fact1618 fact1670 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.LongLexicographicRay)))

private theorem fact1672 : TopologyByExample.HasClosedPoint (sp51) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1673 : ¬(T0Space (sp23)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1674 : ¬(T1Space (sp23)) :=
  propLogic1 _ _ fact1673 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1675 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1676 : TopologyByExample.PathPreconnectedSpace (sp23) :=
  propLogic45 _ _ _ fact1672 fact1675 («conditional_rule.indiscrete-tail-blowup-path-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1677 : ¬(TopologyByExample.ArcConnectedSpace (sp23)) :=
  propLogic24 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1678 : ¬(T2Space (sp23)) :=
  propLogic10 _ _ _ fact1676 fact1677 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1679 : ¬(T25Space (sp23)) :=
  propLogic1 _ _ fact1678 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1680 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp23)) :=
  propLogic0 _ _ fact1679 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1681 : RegularSpace (sp51) :=
  propLogic4 _ _ fact1571 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1682 : RegularSpace (sp23) :=
  propLogic45 _ _ _ fact1672 fact1681 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1683 : CompletelyRegularSpace (sp51) :=
  propLogic105 _ _ fact1570 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1684 : CompletelyRegularSpace (sp23) :=
  propLogic43 _ _ _ fact1672 fact1683 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1685 : ¬(NormalSpace (sp51)) :=
  propLogic32 _ _ fact1574 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1686 : ¬(NormalSpace (sp23)) :=
  propLogic46 _ _ _ fact1672 fact1685 («conditional_rule.indiscrete-tail-blowup-normal» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1687 : ¬(CompletelyNormalSpace (sp51)) :=
  propLogic32 _ _ fact1576 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1688 : ¬(CompletelyNormalSpace (sp23)) :=
  propLogic44 _ _ _ fact1672 fact1687 («conditional_rule.indiscrete-tail-blowup-completely-normal»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1689 : ¬(PerfectlyNormalSpace (sp51)) :=
  propLogic13 _ _ fact1580 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1690 : ¬(PerfectlyNormalSpace (sp23)) :=
  propLogic46 _ _ _ fact1672 fact1689 («conditional_rule.indiscrete-tail-blowup-perfectly-normal»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1691 : PreconnectedSpace (sp51) :=
  propLogic3 _ _ fact1675 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1692 : PreconnectedSpace (sp23) :=
  propLogic43 _ _ _ fact1672 fact1691 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1693 : LocallyConnectedSpace (sp51) :=
  propLogic4 _ _ fact1590 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1694 : LocallyConnectedSpace (sp23) :=
  propLogic45 _ _ _ fact1672 fact1693 («conditional_rule.indiscrete-tail-blowup-locally-connected»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1695 : ¬(LocallyPathConnectedSpace (sp51)) :=
  propLogic32 _ _ fact1592 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1696 : ¬(LocallyPathConnectedSpace (sp23)) :=
  propLogic46 _ _ _ fact1672 fact1695
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1697 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp23)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1698 : ¬(TopologyByExample.BiconnectedSpace (sp23)) :=
  propLogic24 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1699 : ¬(TopologyByExample.HasDispersionPoint (sp23)) :=
  propLogic1 _ _ fact1698 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1700 : ¬(TopologyByExample.StronglyConnectedSpace (sp23)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1701 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp23)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1702 : ¬(TotallyDisconnectedSpace (sp23)) :=
  propLogic0 _ _ fact1701 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1703 : ¬(TotallySeparatedSpace (sp23)) :=
  propLogic1 _ _ fact1678 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1704 : ¬(ZeroDimensionalSpace (sp23)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1705 : ¬(TopologyByExample.ScatteredSpace (sp23)) :=
  propLogic0 _ _ fact1673 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp23)))

private theorem fact1706 : ¬(WeaklyLocallyCompactSpace (sp51)) :=
  propLogic107 _ _ fact1612 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

private theorem fact1707 : ¬(WeaklyLocallyCompactSpace (sp23)) :=
  propLogic46 _ _ _ fact1672 fact1706
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1708 : ¬(DiscreteTopology (sp23)) :=
  propLogic0 _ _ fact1707 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1709 : ¬(TopologicalSpace.MetrizableSpace (sp23)) :=
  propLogic0 _ _ fact1690 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1710 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp23)) :=
  propLogic8 _ _ _ fact1694 fact1696 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp23)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1711 : TopologyByExample.CountablyMetacompactSpace (sp51) :=
  propLogic105 _ _ fact1609 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1712 : TopologyByExample.CountablyMetacompactSpace (sp23) :=
  propLogic43 _ _ _ fact1672 fact1711
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1713 : ¬(CompactSpace (sp51)) :=
  propLogic32 _ _ fact1612 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1714 : ¬(CompactSpace (sp23)) :=
  propLogic44 _ _ _ fact1672 fact1713 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1715 : ¬(ParacompactSpace (sp51)) :=
  propLogic13 _ _ fact1611 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1716 : ¬(ParacompactSpace (sp23)) :=
  propLogic46 _ _ _ fact1672 fact1715 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1717 : RegularSpace (sp34) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared02.fact506 Shared02.fact921
    («conditional_rule.wedge-regular» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1718 : RegularSpace (TopologyByExample.IndiscreteTailBlowUp (sp34)) :=
  propLogic81 _ _ _ Shared03.fact400 fact1717 («conditional_rule.indiscrete-tail-blowup-regular» (X
    := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1719 : CompletelyRegularSpace (sp34) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared02.fact488 Shared02.fact922
    («conditional_rule.wedge-completely-regular» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1720 : CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (sp34)) :=
  propLogic61 _ _ _ Shared03.fact400 fact1719
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1721 : ¬(T0Space (sp22)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1722 : ¬(T1Space (sp22)) :=
  propLogic1 _ _ fact1721 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1723 : ¬(T2Space (sp22)) :=
  propLogic1 _ _ fact1722 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1724 : ¬(T25Space (sp22)) :=
  propLogic1 _ _ fact1723 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1725 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic0 _ _ fact1724 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1726 : RegularSpace (sp22) :=
  propLogic45 _ _ _ fact1672 fact1681 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1727 : CompletelyRegularSpace (sp22) :=
  propLogic43 _ _ _ fact1672 fact1683 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1728 : ¬(NormalSpace (sp22)) :=
  propLogic46 _ _ _ fact1672 fact1685 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1729 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic44 _ _ _ fact1672 fact1687 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1730 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic46 _ _ _ fact1672 fact1689 («conditional_rule.indiscrete-loop-blowup-perfectly-normal»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1731 : PreconnectedSpace (sp22) :=
  propLogic43 _ _ _ fact1672 fact1691 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1732 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic45 _ _ _ fact1672 fact1675 («conditional_rule.indiscrete-loop-blowup-path-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1733 : TopologyByExample.ArcConnectedSpace (sp51) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1734 : TopologyByExample.ArcConnectedSpace (sp22) :=
  propLogic43 _ _ _ fact1672 fact1733 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1735 : LocallyConnectedSpace (sp22) :=
  propLogic45 _ _ _ fact1672 fact1693 («conditional_rule.indiscrete-loop-blowup-locally-connected»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1736 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic46 _ _ _ fact1672 fact1695
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1737 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1738 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  propLogic24 _ _ fact1672 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1739 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact1738 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1740 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1741 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1742 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic0 _ _ fact1741 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1743 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic1 _ _ fact1742 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1744 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic47 _ _ fact1672 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1745 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic0 _ _ fact1721 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp22)))

private theorem fact1746 : ¬(WeaklyLocallyCompactSpace (sp22)) :=
  propLogic46 _ _ _ fact1672 fact1706
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1747 : ¬(DiscreteTopology (sp22)) :=
  propLogic0 _ _ fact1746 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1748 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic0 _ _ fact1730 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1749 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic8 _ _ _ fact1735 fact1736 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1750 : TopologyByExample.CountablyMetacompactSpace (sp22) :=
  propLogic43 _ _ _ fact1672 fact1711
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1751 : ¬(CompactSpace (sp22)) :=
  propLogic44 _ _ _ fact1672 fact1713 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1752 : ¬(ParacompactSpace (sp22)) :=
  propLogic46 _ _ _ fact1672 fact1715 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1753 : T0Space TopologyByExample.LongLexicographicProduct :=
  propLogic3 _ _ fact1562 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1754 : T0Space (sp51) :=
  propLogic105 _ _ fact1753 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1755 : T1Space (sp51) :=
  propLogic105 _ _ fact1562 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1756 : T25Space TopologyByExample.LongLexicographicProduct :=
  propLogic36 _ _ _ fact1753 fact1571 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1757 : T2Space TopologyByExample.LongLexicographicProduct :=
  propLogic3 _ _ fact1756 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1758 : T2Space (sp51) :=
  propLogic4 _ _ fact1757 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1759 : T25Space (sp51) :=
  propLogic105 _ _ fact1756 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1760 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.LongLexicographicProduct :=
  propLogic6 _ _ _ fact1570 fact1753 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1761 : TopologyByExample.FunctionallyHausdorffSpace (sp51) :=
  propLogic105 _ _ fact1760 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1762 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp51)) :=
  propLogic0 _ _ fact1695 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1763 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  have _h3629 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1764 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact1763 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1765 : ¬(TopologyByExample.StronglyConnectedSpace (sp51)) :=
  have _h3634 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

private theorem fact1766 : ¬(Subsingleton (sp51)) :=
  propLogic1 _ _ fact1763 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1767 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  propLogic48 _ _ _ fact1675 fact1766 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1768 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic1 _ _ fact1579 (fun _ ↦ «conditional_rule.metrizable-implies-first-countable» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1769 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  propLogic32 _ _ fact1768 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1770 : ¬(DiscreteTopology (sp51)) :=
  propLogic0 _ _ fact1769 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1771 : ¬(TotallyDisconnectedSpace (sp51)) :=
  propLogic9 _ _ _ fact1691 fact1770 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1772 : ¬(TotallySeparatedSpace (sp51)) :=
  propLogic1 _ _ fact1771 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1773 : ¬(ZeroDimensionalSpace (sp51)) :=
  have _h3651 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1774 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  have _h3654 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1775 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1768 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1776 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  propLogic32 _ _ fact1775 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1777 : T0Space (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared00.fact133 Shared03.fact942
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1778 : ¬(T1Space (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact943
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1779 : ¬(T2Space (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact944
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1780 : ¬(T25Space (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact948
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1781 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact921
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1782 : ¬(RegularSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact932
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1783 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact916
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1784 : NormalSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact469 Shared03.fact928
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1785 : CompletelyNormalSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact430 Shared03.fact915
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1786 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1787 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact439 Shared03.fact917
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1788 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact438 Shared03.fact930
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1789 : TopologyByExample.ArcConnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact1220 Shared03.fact911
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1790 : LocallyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact420 Shared03.fact925
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1791 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact926
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1792 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact924
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1793 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h3693 : Nontrivial TopologyByExample.LongLine := condition905
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact439 Shared03.fact917
    fact861 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y
    := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1794 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact1793 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1795 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1796 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1797 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1798 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1799 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1800 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1801 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1802 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1803 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1804 : TopologyByExample.CountablyMetacompactSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact449 Shared03.fact919
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1805 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1806 : ¬(ParacompactSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact922 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1807 : RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (sp34)) :=
  propLogic81 _ _ _ Shared03.fact400 fact1717 («conditional_rule.indiscrete-loop-blowup-regular» (X
    := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1808 : CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (sp34)) :=
  propLogic61 _ _ _ Shared03.fact400 fact1719
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X := (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1809 : T0Space (sp34) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared03.fact941 Shared00.fact133
    («conditional_rule.wedge-t0» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1810 : T1Space (sp34) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact657 Shared03.fact411
    («conditional_rule.wedge-t1» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1811 : T2Space (sp34) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared01.fact890 Shared03.fact410
    («conditional_rule.wedge-t2» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1812 : T25Space (sp34) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact666 Shared00.fact682
    («conditional_rule.wedge-urysohn» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1813 : TopologyByExample.FunctionallyHausdorffSpace (sp34) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact636 Shared00.fact673
    («conditional_rule.wedge-functionally-hausdorff» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1814 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1815 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  have _h3738 : Nontrivial TopologyByExample.LongLine := condition905
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared03.fact437 Shared03.fact439
    Shared00.fact640 («conditional_rule.wedge-not-biconnected-left» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1816 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic1 _ _ fact1815 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp34)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1817 : ¬(TopologyByExample.StronglyConnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1818 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact663
    («conditional_rule.wedge-totally-path-disconnected» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1819 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact660
    («conditional_rule.wedge-totally-disconnected» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1820 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact665
    («conditional_rule.wedge-totally-separated» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1821 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact669
    («conditional_rule.wedge-zero-dimensional» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1822 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared03.fact937
    («conditional_rule.wedge-scattered» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1823 : ¬(DiscreteTopology (sp34)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact632
    («conditional_rule.wedge-discrete» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1824 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact645
    («conditional_rule.wedge-metrizable» (X := (sp76)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1825 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic150 _ _ _ _ _ Shared03.fact408 Shared03.fact413 Shared00.fact617
    («conditional_rule.wedge-completely-metrizable» (X := (sp76)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1826 : ¬(T0Space (sp38)) :=
  propLogic93 _ _ _ Shared00.fact382 («conditional_rule.sum-t0» (X := (TopologyByExample.LongLine))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1827 : ¬(T1Space (sp38)) :=
  propLogic93 _ _ _ Shared00.fact385 («conditional_rule.sum-t1» (X := (TopologyByExample.LongLine))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1828 : ¬(T2Space (sp38)) :=
  propLogic93 _ _ _ Shared00.fact374 («conditional_rule.sum-t2» (X := (TopologyByExample.LongLine))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1829 : ¬(T25Space (sp38)) :=
  propLogic93 _ _ _ Shared00.fact375 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1830 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact376 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1831 : RegularSpace (sp38) :=
  propLogic137 _ _ _ Shared02.fact921 Shared00.fact381 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1832 : CompletelyRegularSpace (sp38) :=
  propLogic137 _ _ _ Shared02.fact922 Shared00.fact362 («conditional_rule.sum-completely-regular»
    (X := (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1833 : NormalSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact469 Shared00.fact378 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1834 : CompletelyNormalSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact430 Shared00.fact358 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1835 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact354 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1836 : ¬(PreconnectedSpace (sp38)) :=
  have _h3781 : Nonempty TopologyByExample.LongLine := condition1540
  have _h3782 : Nonempty (sp57) := condition1508
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1837 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h3785 : Nonempty TopologyByExample.LongLine := condition1540
  have _h3786 : Nonempty (sp57) := condition1508
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.LongLine)) (Y
    := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1838 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact1837 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1839 : LocallyConnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact420 fact1512 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1840 : LocallyPathConnectedSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact419 Shared00.fact372
    («conditional_rule.sum-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1841 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact373 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1842 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact1836 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1843 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic8 _ _ _ fact1839 fact1837 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1844 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h3801 : Nonempty TopologyByExample.LongLine := condition1540
  have _h3802 : Nonempty (sp57) := condition1508
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.LongLine))
    (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1845 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact386 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1846 : ¬(TotallyDisconnectedSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact387 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1847 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact388 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1848 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact369 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1849 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact383 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1850 : ¬(DiscreteTopology (sp38)) :=
  propLogic93 _ _ _ Shared00.fact370 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1851 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact355 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1852 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact356 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1853 : TopologyByExample.CountablyMetacompactSpace (sp38) :=
  propLogic137 _ _ _ Shared03.fact449 Shared00.fact368
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1854 : ¬(CompactSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact353 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1855 : ¬(ParacompactSpace (sp38)) :=
  propLogic93 _ _ _ Shared00.fact380 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLine)) (Y := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1856 : T0Space (sp16) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact133 Shared00.fact134
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1857 : ¬(T1Space (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact135
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1858 : ¬(T2Space (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact98
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1859 : ¬(T25Space (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact118
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1860 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact119
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1861 : ¬(RegularSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact107
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1862 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact108
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1863 : ¬(NormalSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact105
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1864 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact106
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1865 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact125
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1866 : PreconnectedSpace (sp16) :=
  propLogic185 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared03.fact439 Shared00.fact110
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1867 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared03.fact438 Shared00.fact109
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1868 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact95
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1869 : LocallyPathConnectedSpace (sp62) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1870 : LocallyConnectedSpace (sp62) :=
  propLogic3 _ _ fact1869 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1871 : LocallyConnectedSpace (sp16) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared03.fact420 fact1870
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1872 : LocallyPathConnectedSpace (sp16) :=
  propLogic184 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared03.fact419 fact1869
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1873 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact123
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1874 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic62 _ _ Shared00.fact678 («conditional_rule.closed-extension-dispersion-point» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1875 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  have _h3865 : Nontrivial TopologyByExample.LongLine := condition905
  propLogic110 _ _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared03.fact439 Shared00.fact110
    fact1874 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y
    := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1876 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact1875 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1877 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic186 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1878 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact137
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1879 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact136
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1880 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact138
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1881 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact116
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1882 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact131
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1883 : ¬(DiscreteTopology (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact117
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1884 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact99
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1885 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact100
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1886 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic185 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared03.fact449 Shared00.fact115
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1887 : ¬(CompactSpace (sp16)) :=
  propLogic192 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact97
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1888 : ¬(ParacompactSpace (sp16)) :=
  propLogic191 _ _ _ _ _ Shared03.fact413 Shared00.fact121 Shared00.fact124
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1889 : ¬(T0Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact842
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1890 : ¬(T1Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact843
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1891 : ¬(T2Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact844
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1892 : ¬(T25Space (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact848
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1893 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact828
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1894 : ¬(RegularSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact841
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1895 : ¬(CompletelyRegularSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact824
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1896 : NormalSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact469 Shared00.fact837
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1897 : CompletelyNormalSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact430 Shared00.fact823
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1898 : ¬(PerfectlyNormalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1899 : PreconnectedSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact439 Shared00.fact825
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1900 : TopologyByExample.PathPreconnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact438 Shared00.fact839
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1901 : ¬(TopologyByExample.ArcConnectedSpace (sp21)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact819
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1902 : LocallyConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact420 Shared00.fact834
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1903 : LocallyPathConnectedSpace (sp21) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact419 Shared00.fact835
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1904 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp21)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact833
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

private theorem fact1905 : ¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))) :=
  propLogic62 _ _ Shared03.fact657 («conditional_rule.open-extension-dispersion-point» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1906 : ¬(TopologyByExample.BiconnectedSpace (sp21)) :=
  have _h3928 : Nontrivial TopologyByExample.LongLine := condition905
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact439 Shared00.fact825
    fact1905 («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLine)) (Y
    := (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1907 : ¬(TopologyByExample.HasDispersionPoint (sp21)) :=
  propLogic1 _ _ fact1906 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp21)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1908 : ¬(TopologyByExample.StronglyConnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1909 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1910 : ¬(TotallyDisconnectedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1911 : ¬(TotallySeparatedSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1912 : ¬(ZeroDimensionalSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1913 : ¬(TopologyByExample.ScatteredSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1914 : ¬(DiscreteTopology (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1915 : ¬(TopologicalSpace.MetrizableSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1916 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1917 : TopologyByExample.CountablyMetacompactSpace (sp21) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact449 Shared00.fact827
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1918 : ¬(CompactSpace (sp21)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1919 : ¬(ParacompactSpace (sp21)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared00.fact829 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1920 : ¬(T0Space (sp58)) :=
  propLogic47 _ _ Shared03.fact413 («conditional_rule.indiscrete-tail-blowup-not-t0» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1921 : ¬(T1Space (sp58)) :=
  propLogic1 _ _ fact1920 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1922 : TopologyByExample.PathPreconnectedSpace (sp58) :=
  propLogic45 _ _ _ Shared03.fact413 Shared03.fact438
    («conditional_rule.indiscrete-tail-blowup-path-connected» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1923 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic24 _ _ Shared03.fact413 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1924 : ¬(T2Space (sp58)) :=
  propLogic10 _ _ _ fact1922 fact1923 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1925 : ¬(T25Space (sp58)) :=
  propLogic1 _ _ fact1924 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1926 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic0 _ _ fact1925 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1927 : RegularSpace (sp58) :=
  propLogic45 _ _ _ Shared03.fact413 Shared02.fact921
    («conditional_rule.indiscrete-tail-blowup-regular» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1928 : CompletelyRegularSpace (sp58) :=
  propLogic43 _ _ _ Shared03.fact413 Shared02.fact922
    («conditional_rule.indiscrete-tail-blowup-completely-regular» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1929 : NormalSpace (sp58) :=
  propLogic45 _ _ _ Shared03.fact413 Shared03.fact469
    («conditional_rule.indiscrete-tail-blowup-normal» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1930 : CompletelyNormalSpace (sp58) :=
  propLogic43 _ _ _ Shared03.fact413 Shared03.fact430
    («conditional_rule.indiscrete-tail-blowup-completely-normal» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1931 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic46 _ _ _ Shared03.fact413 Shared02.fact905
    («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1932 : PreconnectedSpace (sp58) :=
  propLogic43 _ _ _ Shared03.fact413 Shared03.fact439
    («conditional_rule.indiscrete-tail-blowup-connected» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1933 : LocallyConnectedSpace (sp58) :=
  propLogic45 _ _ _ Shared03.fact413 Shared03.fact420
    («conditional_rule.indiscrete-tail-blowup-locally-connected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1934 : LocallyPathConnectedSpace (sp58) :=
  propLogic45 _ _ _ Shared03.fact413 Shared03.fact419
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1935 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic47 _ _ Shared03.fact413
    («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1936 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic24 _ _ Shared03.fact413 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1937 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic1 _ _ fact1936 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1938 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  propLogic47 _ _ Shared03.fact413
    («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1939 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic47 _ _ Shared03.fact413
    («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1940 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic0 _ _ fact1939 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1941 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic1 _ _ fact1924 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1942 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic47 _ _ Shared03.fact413 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional»
    (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1943 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic0 _ _ fact1920 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1944 : ¬(DiscreteTopology (sp58)) :=
  propLogic0 _ _ fact1942 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1945 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic0 _ _ fact1931 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1946 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic0 _ _ fact1945 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1947 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic43 _ _ _ Shared03.fact413 Shared03.fact449
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1948 : ¬(CompactSpace (sp58)) :=
  propLogic44 _ _ _ Shared03.fact413 Shared03.fact414
    («conditional_rule.indiscrete-tail-blowup-compact» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1949 : ¬(ParacompactSpace (sp58)) :=
  propLogic46 _ _ _ Shared03.fact413 Shared03.fact472
    («conditional_rule.indiscrete-tail-blowup-paracompact» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1950 : TopologyByExample.PathPreconnectedSpace (sp57) :=
  propLogic45 _ _ _ Shared03.fact413 Shared03.fact438
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1951 : TopologyByExample.ArcConnectedSpace (sp57) :=
  propLogic43 _ _ _ Shared03.fact413 Shared03.fact1220
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1952 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic24 _ _ Shared03.fact413 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1953 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact1952 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1954 : T0Space (sp66) :=
  propLogic178 _ _ Shared00.fact133 Shared00.fact133 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1955 : T1Space (sp66) :=
  propLogic178 _ _ Shared03.fact411 Shared03.fact411 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1956 : T2Space (sp66) :=
  propLogic178 _ _ Shared03.fact410 Shared03.fact410 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1957 : T25Space (sp66) :=
  propLogic178 _ _ Shared00.fact682 Shared00.fact682 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1958 : TopologyByExample.FunctionallyHausdorffSpace (sp66) :=
  propLogic178 _ _ Shared00.fact673 Shared00.fact673 («conditional_rule.sum-functionally-hausdorff»
    (X := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1959 : RegularSpace (sp66) :=
  propLogic178 _ _ Shared02.fact921 Shared02.fact921 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1960 : CompletelyRegularSpace (sp66) :=
  propLogic178 _ _ Shared02.fact922 Shared02.fact922 («conditional_rule.sum-completely-regular» (X
    := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1961 : NormalSpace (sp66) :=
  propLogic178 _ _ Shared03.fact469 Shared03.fact469 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1962 : CompletelyNormalSpace (sp66) :=
  propLogic178 _ _ Shared03.fact430 Shared03.fact430 («conditional_rule.sum-completely-normal» (X
    := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1963 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic179 _ _ Shared02.fact905 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1964 : ¬(PreconnectedSpace (sp66)) :=
  have _h4045 : Nonempty TopologyByExample.LongLine := condition1540
  have _h4046 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1965 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h4049 : Nonempty TopologyByExample.LongLine := condition1540
  have _h4050 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.LongLine)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1966 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact1965 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1967 : LocallyConnectedSpace (sp66) :=
  propLogic178 _ _ Shared03.fact420 Shared03.fact420 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1968 : LocallyPathConnectedSpace (sp66) :=
  propLogic178 _ _ Shared03.fact419 Shared03.fact419 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1969 : TopologyByExample.LocallyArcConnectedSpace (sp66) :=
  propLogic178 _ _ Shared03.fact418 Shared03.fact418 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1970 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact1964 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1971 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  propLogic179 _ _ Shared02.fact908 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1972 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic12 _ _ _ fact1955 fact1971 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1973 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h4067 : Nonempty TopologyByExample.LongLine := condition1540
  have _h4068 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.LongLine))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1974 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic179 _ _ Shared00.fact678 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1975 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic179 _ _ Shared00.fact680 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1976 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic179 _ _ Shared02.fact968 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1977 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic179 _ _ Shared00.fact130 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1978 : ¬(DiscreteTopology (sp66)) :=
  propLogic179 _ _ Shared02.fact907 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1979 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic179 _ _ Shared02.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1980 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic179 _ _ Shared00.fact671 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1981 : TopologyByExample.CountablyMetacompactSpace (sp66) :=
  propLogic178 _ _ Shared03.fact449 Shared03.fact449 («conditional_rule.sum-countably-metacompact»
    (X := (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1982 : ¬(CompactSpace (sp66)) :=
  propLogic179 _ _ Shared03.fact414 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1983 : ¬(ParacompactSpace (sp66)) :=
  propLogic179 _ _ Shared03.fact472 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1984 : CompletelyNormalSpace (sp73) :=
  have _h4091 : Nonempty (WithTopology Bool ⊤) := condition706
  propLogic43 _ _ _ Shared03.fact596 Shared03.fact430
    («conditional_rule.product-indiscrete-left-completely-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1985 : ¬(TopologyByExample.BiconnectedSpace (sp73)) :=
  propLogic194 _ _ _ Shared03.fact597 Shared00.fact677
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1986 : ¬(TopologyByExample.HasDispersionPoint (sp73)) :=
  propLogic1 _ _ fact1985 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp73)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1987 : ¬(TopologyByExample.BiconnectedSpace TopologyByExample.LongLine) :=
  propLogic38 _ _ _ Shared03.fact418 Shared02.fact907 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1988 : ¬(TopologyByExample.HasDispersionPoint TopologyByExample.LongLine) :=
  propLogic1 _ _ fact1987 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1989 : ¬(T0Space (sp43)) :=
  propLogic13 _ _ Shared00.fact1017 («conditional_rule.closed-extension-t0» (X := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem condition1990 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) :=
    by
  have h4105 : Nonempty (WithTopology Bool ⊤) := condition706
  let : Nonempty (WithTopology Bool ⊤) := h4105
  have h4104 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := inferInstance
  exact h4104

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1991 : ¬(T1Space (sp43)) :=
  have _h4106 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-t1» (X := ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1992 : ¬(T2Space (sp43)) :=
  have _h4109 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-t2» (X := ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1993 : ¬(T25Space (sp43)) :=
  propLogic1 _ _ fact1992 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1994 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic0 _ _ fact1993 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1995 : ¬(RegularSpace (sp43)) :=
  have _h4116 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-regular» (X := ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1996 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic0 _ _ fact1995 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (sp43)))

private theorem fact1997 : PreirreducibleSpace (sp43) :=
  propLogic25 _ («conditional_rule.closed-extension-hyperconnected» (X := ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1998 : TopologyByExample.StronglyConnectedSpace (sp43) :=
  propLogic4 _ _ fact1997 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (sp43)))

private theorem fact1999 : ¬(TopologyByExample.UltraconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  have _h4127 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h4128 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-ultraconnected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

private theorem fact2000 : ¬(TopologyByExample.UltraconnectedSpace (sp43)) :=
  propLogic13 _ _ fact1999 («conditional_rule.closed-extension-ultraconnected» (X := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2001 : ¬(NormalSpace (sp43)) :=
  propLogic8 _ _ _ fact1998 fact2000 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X := (sp43)))

private theorem fact2002 : ¬(PreirreducibleSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  have _h4136 : Nonempty (WithTopology Bool ⊤) := condition706
  have _h4137 : Nonempty TopologyByExample.LongLine := condition1540
  propLogic22 _ («conditional_rule.sum-not-hyperconnected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.LongLine)))

private theorem fact2003 : ¬(TopologyByExample.HereditarilyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic0 _ _ fact2002 (fun _ ↦ «conditional_rule.hereditarily-connected-implies-hyperconnected»
    (X := ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact2004 : ¬(TopologyByExample.HereditarilyConnectedSpace (sp43)) :=
  propLogic13 _ _ fact2003 («conditional_rule.closed-extension-hereditarily-connected» (X :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2005 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic2 _ _ _ fact1997 fact2004 (fun _ _ ↦
    «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2006 : ¬(PerfectlyNormalSpace (sp43)) :=
  have _h4143 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-perfectly-normal» (X := ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2007 : TopologyByExample.PathPreconnectedSpace (sp43) :=
  propLogic25 _ («conditional_rule.closed-extension-path-connected» (X := ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2008 : PreconnectedSpace (sp43) :=
  propLogic3 _ _ fact2007 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2009 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  have _h4150 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-arc-connected» (X := ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2010 : LocallyPathConnectedSpace (sp43) :=
  propLogic25 _ («conditional_rule.closed-extension-locally-path-connected» (X := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2011 : LocallyConnectedSpace (sp43) :=
  propLogic3 _ _ fact2010 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2012 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  have _h4157 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-locally-arc-connected» (X := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact2013 : ¬(Finite ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic93 _ _ _ Shared00.fact672 («conditional_rule.sum-finite» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.LongLine)))

private theorem fact2014 : ¬(Finite (sp43)) :=
  propLogic13 _ _ fact2013 («conditional_rule.closed-extension-finite» (X := ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2015 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  propLogic196 _ _ _ fact1989 fact2014 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-finite» (X := (sp43)) (h2 := h2))

private theorem fact2016 : ¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact657 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2017 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic62 _ _ fact2016 («conditional_rule.closed-extension-dispersion-point» (X :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2018 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic1 _ _ fact1991 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2019 : ¬(TotallyDisconnectedSpace (sp43)) :=
  have _h4172 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-totally-disconnected» (X := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2020 : ¬(TotallySeparatedSpace (sp43)) :=
  have _h4175 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-totally-separated» (X := ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2021 : ¬(ZeroDimensionalSpace (sp43)) :=
  have _h4178 : Nonempty ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)) := condition1990
  propLogic22 _ («conditional_rule.closed-extension-not-zero-dimensional» (X := ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact2022 : ¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) :=
  propLogic68 _ _ _ Shared03.fact599 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2023 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic13 _ _ fact2022 («conditional_rule.closed-extension-scattered» (X := ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2024 : ¬(DiscreteTopology (sp43)) :=
  propLogic0 _ _ fact2021 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2025 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic0 _ _ fact1992 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2026 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic0 _ _ fact2025 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp43)))

private theorem fact2027 : CountablyCompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)) :=
  propLogic137 _ _ _ Shared01.fact422 Shared03.fact447 («conditional_rule.sum-countably-compact» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.LongLine)))

private theorem fact2028 : CountablyCompactSpace (sp43) :=
  propLogic14 _ _ fact2027 («conditional_rule.closed-extension-countably-compact» (X :=
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))

private theorem fact2029 : TopologyByExample.CountablyParacompactSpace (sp43) :=
  propLogic4 _ _ fact2028 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2030 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic3 _ _ fact2029 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp43)))

private theorem fact2031 : ¬(CompactSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))) :=
  propLogic93 _ _ _ Shared03.fact414 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2032 : ¬(CompactSpace (sp43)) :=
  propLogic13 _ _ fact2031 («conditional_rule.closed-extension-compact» (X := ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2033 : ¬(ParacompactSpace (sp43)) :=
  propLogic10 _ _ _ fact2028 fact2032 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X := (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2034 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic223 _ _ _ Shared03.fact439 fact1987
    («conditional_rule.closed-extension-biconnected-reflection» (X :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2035 : T0Space (sp19) :=
  propLogic72 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact998 Shared03.fact999
    («conditional_rule.wedge-t0» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2036 : T1Space (sp19) :=
  propLogic72 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact993 Shared03.fact994
    («conditional_rule.wedge-t1» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2037 : T2Space (sp19) :=
  propLogic72 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact954 Shared03.fact1000
    («conditional_rule.wedge-t2» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2038 : T25Space (sp19) :=
  propLogic72 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact1002 Shared03.fact1003
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2039 : TopologyByExample.FunctionallyHausdorffSpace (sp19) :=
  propLogic70 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact978 Shared03.fact979
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.Mysior)) (Y :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2040 : RegularSpace (sp19) :=
  propLogic72 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact991 Shared03.fact992
    («conditional_rule.wedge-regular» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2041 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact973
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2042 : ¬(NormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact970 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2043 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact971
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2044 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact964
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2045 : ¬(PreconnectedSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact698
    («conditional_rule.wedge-connected» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2046 : ¬(TopologyByExample.PathPreconnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact707
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2047 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 fact1190 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2048 : ¬(LocallyConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact982
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2049 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact703
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2050 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact701
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2051 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic0 _ _ fact2045 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2052 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact2051 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2053 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact706
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2054 : TopologyByExample.TotallyPathDisconnectedSpace (sp19) :=
  propLogic72 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact952 Shared03.fact953
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.Mysior)) (Y :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2055 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic74 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact995
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2056 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic74 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact1001
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2057 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact715
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2058 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic74 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact996
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2059 : ¬(DiscreteTopology (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact981
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2060 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact687
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2061 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 Shared00.fact688
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.Mysior)) (Y :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2062 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic70 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact969 fact1353
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.Mysior)) (Y :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2063 : ¬(CompactSpace (sp19)) :=
  propLogic114 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact961
    («conditional_rule.wedge-compact» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2064 : ¬(ParacompactSpace (sp19)) :=
  propLogic73 _ _ _ _ _ fact1177 Shared03.fact980 Shared03.fact987
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.Mysior)) (Y := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2065 : T0Space (sp68) :=
  propLogic105 _ _ fact1 («conditional_rule.pathless-cone-t0» (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2066 : T1Space (sp68) :=
  propLogic105 _ _ fact4 («conditional_rule.pathless-cone-t1» (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2067 : T2Space (sp68) :=
  propLogic4 _ _ fact3 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2068 : ¬(T25Space (sp68)) :=
  propLogic107 _ _ fact7 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2069 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp68)) :=
  propLogic107 _ _ fact11 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2070 : ¬(RegularSpace (sp68)) :=
  propLogic107 _ _ fact13 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2071 : ¬(CompletelyRegularSpace (sp68)) :=
  propLogic32 _ _ fact15 («conditional_rule.pathless-cone-completely-regular-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2072 : ¬(NormalSpace (sp68)) :=
  propLogic32 _ _ fact19 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2073 : ¬(CompletelyNormalSpace (sp68)) :=
  propLogic32 _ _ fact22 («conditional_rule.pathless-cone-completely-normal-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2074 : ¬(PerfectlyNormalSpace (sp68)) :=
  propLogic32 _ _ fact24 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2075 : PreconnectedSpace (sp68) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X := (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2076 : TopologyByExample.TotallyPathDisconnectedSpace (sp68) :=
  propLogic4 _ _ fact979 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2077 : ¬(TopologyByExample.BiconnectedSpace (sp68)) :=
  have _h4293 : Nonempty TopologyByExample.MisraE0 := condition8
  propLogic24 _ _ fact3 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.MisraE0)))

private theorem fact2078 : ¬(Subsingleton (sp68)) :=
  propLogic1 _ _ fact2077 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2079 : ¬(TopologyByExample.PathPreconnectedSpace (sp68)) :=
  propLogic2 _ _ _ fact2076 fact2078 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2080 : ¬(TopologyByExample.ArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact2079 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2081 : ¬(LocallyConnectedSpace (sp68)) :=
  propLogic32 _ _ fact37 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2082 : ¬(LocallyPathConnectedSpace (sp68)) :=
  propLogic1 _ _ fact2081 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2083 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp68)) :=
  propLogic0 _ _ fact2082 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2084 : ¬(TopologyByExample.HasDispersionPoint (sp68)) :=
  propLogic1 _ _ fact2077 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp68)))

private theorem fact2085 : ¬(TopologyByExample.PseudocompactSpace (sp68)) :=
  propLogic32 _ _ fact27 («conditional_rule.pathless-cone-pseudocompact-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2086 : ¬(TopologyByExample.StronglyConnectedSpace (sp68)) :=
  propLogic1 _ _ fact2085 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X
    := (sp68)))

private theorem fact2087 : ¬(WeaklyLocallyCompactSpace (sp68)) :=
  propLogic32 _ _ fact60 («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2088 : ¬(DiscreteTopology (sp68)) :=
  propLogic0 _ _ fact2087 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2089 : ¬(TotallyDisconnectedSpace (sp68)) :=
  propLogic9 _ _ _ fact2075 fact2088 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2090 : ¬(TotallySeparatedSpace (sp68)) :=
  propLogic0 _ _ fact2068 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2091 : ¬(ZeroDimensionalSpace (sp68)) :=
  propLogic1 _ _ fact2071 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular»
    (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2092 : ¬(TopologyByExample.ScatteredSpace (sp68)) :=
  propLogic8 _ _ _ fact2066 fact2089 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2093 : ¬(TopologicalSpace.MetrizableSpace (sp68)) :=
  propLogic0 _ _ fact2070 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2094 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp68)) :=
  propLogic0 _ _ fact2093 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp68)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2095 : TopologyByExample.CountablyMetacompactSpace (sp68) :=
  propLogic18 _ _ fact18 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2096 : ¬(CompactSpace (sp68)) :=
  propLogic13 _ _ fact60 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2097 : ¬(ParacompactSpace (sp68)) :=
  propLogic13 _ _ fact62 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.MisraE0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2098 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ Shared03.fact956 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected»
    (X := (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2099 : T0Space (sp63) :=
  propLogic105 _ _ Shared02.fact637 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2100 : T1Space (sp63) :=
  propLogic105 _ _ Shared02.fact645 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2101 : T2Space (sp63) :=
  propLogic4 _ _ Shared02.fact630 (fun _ ↦ «conditional_rule.pathless-cone-t2» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2102 : T25Space (sp63) :=
  propLogic105 _ _ Shared02.fact649 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2103 : TopologyByExample.FunctionallyHausdorffSpace (sp63) :=
  propLogic105 _ _ Shared02.fact638 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2104 : RegularSpace (sp63) :=
  propLogic105 _ _ Shared02.fact644 («conditional_rule.pathless-cone-regular» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2105 : CompletelyRegularSpace (sp63) :=
  propLogic4 _ _ Shared02.fact625 (fun _ ↦ «conditional_rule.pathless-cone-completely-regular» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2106 : ¬(NormalSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact617 («conditional_rule.pathless-cone-normal-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2107 : ¬(CompletelyNormalSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact623 («conditional_rule.pathless-cone-completely-normal-reflection»
    (X := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2108 : ¬(PerfectlyNormalSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact618 («conditional_rule.pathless-cone-perfectly-normal-reflection» (X
    := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2109 : PreconnectedSpace (sp63) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2110 : TopologyByExample.TotallyPathDisconnectedSpace (sp63) :=
  propLogic4 _ _ Shared02.fact647 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2111 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  have _h4362 : Nonempty TopologyByExample.MADPsiSpace := condition1258
  propLogic24 _ _ Shared02.fact630 («conditional_rule.pathless-cone-not-biconnected» (X :=
    (TopologyByExample.MADPsiSpace)))

private theorem fact2112 : ¬(Subsingleton (sp63)) :=
  propLogic1 _ _ fact2111 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2113 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  propLogic2 _ _ _ fact2110 fact2112 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2114 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact2113 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2115 : ¬(LocallyConnectedSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact640 («conditional_rule.pathless-cone-locally-connected-reflection»
    (X := (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2116 : ¬(LocallyPathConnectedSpace (sp63)) :=
  propLogic1 _ _ fact2115 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2117 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact2116 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2118 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact2111 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

private theorem fact2119 : ¬(IndiscreteTopology (sp63)) :=
  propLogic0 _ _ fact2108 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2120 : ¬(TopologyByExample.StronglyConnectedSpace (sp63)) :=
  propLogic48 _ _ _ fact2105 fact2119 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X := (sp63)))

private theorem fact2121 : ¬(WeaklyLocallyCompactSpace (sp63)) :=
  propLogic32 _ _ Shared02.fact616
    («conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2122 : ¬(DiscreteTopology (sp63)) :=
  propLogic0 _ _ fact2121 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2123 : ¬(TotallyDisconnectedSpace (sp63)) :=
  propLogic9 _ _ _ fact2109 fact2122 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2124 : ¬(TotallySeparatedSpace (sp63)) :=
  propLogic1 _ _ fact2123 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2125 : ¬(ZeroDimensionalSpace (sp63)) :=
  propLogic9 _ _ _ fact2109 fact2119 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2126 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  propLogic8 _ _ _ fact2100 fact2123 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2127 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  propLogic0 _ _ fact2108 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2128 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  propLogic0 _ _ fact2127 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2129 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic18 _ _ Shared02.fact621 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2130 : ¬(CompactSpace (sp63)) :=
  propLogic13 _ _ Shared02.fact616 («conditional_rule.pathless-cone-compact» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2131 : ¬(ParacompactSpace (sp63)) :=
  propLogic13 _ _ Shared02.fact642 («conditional_rule.pathless-cone-paracompact» (X :=
    (TopologyByExample.MADPsiSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2132 : T0Space (sp72) :=
  propLogic138 _ _ _ Shared01.fact860 fact1753 («conditional_rule.sum-t0» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2133 : T1Space (sp72) :=
  propLogic138 _ _ _ Shared01.fact828 fact1562 («conditional_rule.sum-t1» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2134 : T2Space (sp72) :=
  propLogic138 _ _ _ Shared01.fact827 fact1757 («conditional_rule.sum-t2» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2135 : T25Space (sp72) :=
  propLogic138 _ _ _ Shared01.fact875 fact1756 («conditional_rule.sum-urysohn» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2136 : TopologyByExample.FunctionallyHausdorffSpace (sp72) :=
  propLogic138 _ _ _ Shared01.fact848 fact1760 («conditional_rule.sum-functionally-hausdorff» (X :=
    (Bool)) (Y := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2137 : RegularSpace (sp72) :=
  propLogic138 _ _ _ Shared01.fact852 fact1571 («conditional_rule.sum-regular» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2138 : CompletelyRegularSpace (sp72) :=
  propLogic138 _ _ _ Shared01.fact838 fact1570 («conditional_rule.sum-completely-regular» (X :=
    (Bool)) (Y := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2139 : ¬(NormalSpace (sp72)) :=
  propLogic97 _ _ _ fact1574 («conditional_rule.sum-normal» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2140 : ¬(CompletelyNormalSpace (sp72)) :=
  propLogic97 _ _ _ fact1576 («conditional_rule.sum-completely-normal» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2141 : ¬(PerfectlyNormalSpace (sp72)) :=
  propLogic97 _ _ _ fact1580 («conditional_rule.sum-perfectly-normal» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

private theorem condition2142 : Nonempty Bool := by
  have h4424 : Nontrivial Bool := inferInstance
  let : Nontrivial Bool := h4424
  have h4423 : Nonempty Bool := (by
    let X := Bool
    let h_nontrivial := h4424
    exact (inferInstance))
  exact h4423

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2143 : ¬(PreconnectedSpace (sp72)) :=
  have _h4425 : Nonempty Bool := condition2142
  have _h4426 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2144 : ¬(TopologyByExample.PathPreconnectedSpace (sp72)) :=
  have _h4429 : Nonempty Bool := condition2142
  have _h4430 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2145 : ¬(TopologyByExample.ArcConnectedSpace (sp72)) :=
  propLogic0 _ _ fact2144 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2146 : LocallyConnectedSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact281 fact1590 («conditional_rule.sum-locally-connected» (X :=
    (Bool)) (Y := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2147 : ¬(LocallyPathConnectedSpace (sp72)) :=
  propLogic97 _ _ _ fact1592 («conditional_rule.sum-locally-path-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2148 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1592 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2149 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp72)) :=
  propLogic97 _ _ _ fact2148 («conditional_rule.sum-locally-arc-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2150 : ¬(TopologyByExample.BiconnectedSpace (sp72)) :=
  propLogic0 _ _ fact2143 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2151 : ¬(TopologyByExample.HasDispersionPoint (sp72)) :=
  propLogic8 _ _ _ fact2146 fact2144 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp72)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2152 : ¬(TopologyByExample.StronglyConnectedSpace (sp72)) :=
  have _h4447 : Nonempty Bool := condition2142
  have _h4448 : Nonempty TopologyByExample.LongLexicographicProduct := condition1563
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2153 : TopologyByExample.TotallyPathDisconnectedSpace (sp72) :=
  propLogic138 _ _ _ Shared01.fact870 fact1561 («conditional_rule.sum-totally-path-disconnected» (X
    := (Bool)) (Y := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2154 : ¬(TotallyDisconnectedSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic9 _ _ _ fact1582 fact1585 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2155 : ¬(TotallyDisconnectedSpace (sp72)) :=
  propLogic97 _ _ _ fact2154 («conditional_rule.sum-totally-disconnected» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2156 : ¬(TotallySeparatedSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic1 _ _ fact2154 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2157 : ¬(TotallySeparatedSpace (sp72)) :=
  propLogic97 _ _ _ fact2156 («conditional_rule.sum-totally-separated» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2158 : ¬(ZeroDimensionalSpace TopologyByExample.LongLexicographicProduct) :=
  propLogic9 _ _ _ fact1590 fact1580 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2159 : ¬(ZeroDimensionalSpace (sp72)) :=
  propLogic97 _ _ _ fact2158 («conditional_rule.sum-zero-dimensional» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2160 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic8 _ _ _ fact1562 fact2154 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2161 : ¬(TopologyByExample.ScatteredSpace (sp72)) :=
  propLogic97 _ _ _ fact2160 («conditional_rule.sum-scattered» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2162 : ¬(DiscreteTopology TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1768 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2163 : ¬(DiscreteTopology (sp72)) :=
  propLogic97 _ _ _ fact2162 («conditional_rule.sum-discrete» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2164 : ¬(TopologicalSpace.MetrizableSpace (sp72)) :=
  propLogic97 _ _ _ fact1768 («conditional_rule.sum-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2165 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp72)) :=
  propLogic97 _ _ _ fact1775 («conditional_rule.sum-completely-metrizable» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2166 : TopologyByExample.CountablyMetacompactSpace (sp72) :=
  propLogic138 _ _ _ Shared00.fact277 fact1609 («conditional_rule.sum-countably-metacompact» (X :=
    (Bool)) (Y := (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2167 : ¬(CompactSpace (sp72)) :=
  propLogic97 _ _ _ fact1612 («conditional_rule.sum-compact» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2168 : ¬(ParacompactSpace (sp72)) :=
  propLogic97 _ _ _ fact1611 («conditional_rule.sum-paracompact» (X := (Bool)) (Y :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2169 : T0Space TopologyByExample.LongLexicographicRay :=
  propLogic3 _ _ fact1616 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2170 : T0Space (sp15) :=
  propLogic158 _ _ _ fact2169 Shared02.fact1015 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2171 : T1Space (sp15) :=
  propLogic158 _ _ _ fact1616 Shared02.fact1016 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2172 : T2Space (sp15) :=
  propLogic158 _ _ _ fact1625 Shared02.fact1012 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2173 : T25Space TopologyByExample.LongLexicographicRay :=
  propLogic36 _ _ _ fact2169 fact1627 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2174 : T25Space (sp15) :=
  propLogic158 _ _ _ fact2173 Shared02.fact1019 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2175 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.LongLexicographicRay :=
  propLogic6 _ _ _ fact1629 fact2169 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2176 : TopologyByExample.FunctionallyHausdorffSpace (sp15) :=
  propLogic158 _ _ _ fact2175 Shared02.fact1004 («conditional_rule.sum-functionally-hausdorff» (X
    := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2177 : RegularSpace (sp15) :=
  propLogic158 _ _ _ fact1627 Shared02.fact1014 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2178 : CompletelyRegularSpace (sp15) :=
  propLogic158 _ _ _ fact1629 Shared02.fact995 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2179 : NormalSpace (sp15) :=
  propLogic158 _ _ _ fact1632 Shared02.fact1013 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2180 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic157 _ _ _ Shared02.fact989 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2181 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic159 _ _ _ fact1635 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

private theorem condition2182 : Nonempty TopologyByExample.LexicographicHilbertCube := by
  have h4511 : Nonempty TopologyByExample.LexicographicHilbertCube := inferInstance
  exact h4511

private theorem condition2183 : Nonempty ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) := by
  have h4512 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2182
  let : Nonempty TopologyByExample.LexicographicHilbertCube := h4512
  have h4513 : Nonempty TopologyByExample.LexicographicHilbertCube := condition2182
  let : Nonempty TopologyByExample.LexicographicHilbertCube := h4513
  have h4510 : Nonempty ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) := inferInstance
  exact h4510

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2184 : ¬(PreconnectedSpace (sp15)) :=
  have _h4509 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  have _h4514 : Nonempty ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) := condition2183
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2185 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  have _h4517 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  have _h4518 : Nonempty ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) := condition2183
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2186 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic0 _ _ fact2185 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2187 : LocallyConnectedSpace (sp15) :=
  propLogic158 _ _ _ fact1646 Shared02.fact1011 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2188 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic159 _ _ _ fact1650 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2189 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic0 _ _ fact1650 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2190 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic159 _ _ _ fact2189 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2191 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic0 _ _ fact2184 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp15)))

private theorem fact2192 : ¬(TopologyByExample.HasCountableDispersionSet (sp15)) :=
  propLogic157 _ _ _ Shared02.fact1009 («conditional_rule.sum-has-countable-dispersion-set» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2193 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact2192 (fun _ ↦
    «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2194 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  have _h4537 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  have _h4538 : Nonempty ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) := condition2183
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2195 : TopologyByExample.TotallyPathDisconnectedSpace (sp15) :=
  propLogic158 _ _ _ fact1615 Shared02.fact1017 («conditional_rule.sum-totally-path-disconnected»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2196 : ¬(TotallyDisconnectedSpace TopologyByExample.LongLexicographicRay) :=
  propLogic9 _ _ _ fact1637 fact1649 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2197 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic159 _ _ _ fact2196 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2198 : ¬(TotallySeparatedSpace TopologyByExample.LongLexicographicRay) :=
  propLogic1 _ _ fact2196 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2199 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic159 _ _ _ fact2198 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2200 : ¬(ZeroDimensionalSpace TopologyByExample.LongLexicographicRay) :=
  propLogic9 _ _ _ fact1646 fact1635 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2201 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic159 _ _ _ fact2200 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2202 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic8 _ _ _ fact1616 fact2196 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2203 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic159 _ _ _ fact2202 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2204 : ¬(DiscreteTopology (sp15)) :=
  propLogic159 _ _ _ fact1649 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2205 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic159 _ _ _ fact1648 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2206 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic0 _ _ fact1648 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2207 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic159 _ _ _ fact2206 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2208 : TopologyByExample.CountablyMetacompactSpace (sp15) :=
  propLogic158 _ _ _ fact1667 Shared02.fact1001 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2209 : ¬(CompactSpace (sp15)) :=
  propLogic159 _ _ _ fact1639 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2210 : ¬(ParacompactSpace (sp15)) :=
  propLogic159 _ _ _ fact1670 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2211 : T0Space (sp46) :=
  propLogic178 _ _ fact2169 fact2169 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2212 : T1Space (sp46) :=
  propLogic178 _ _ fact1616 fact1616 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2213 : T2Space (sp46) :=
  propLogic178 _ _ fact1625 fact1625 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2214 : T25Space (sp46) :=
  propLogic178 _ _ fact2173 fact2173 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2215 : TopologyByExample.FunctionallyHausdorffSpace (sp46) :=
  propLogic178 _ _ fact2175 fact2175 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2216 : RegularSpace (sp46) :=
  propLogic178 _ _ fact1627 fact1627 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2217 : CompletelyRegularSpace (sp46) :=
  propLogic178 _ _ fact1629 fact1629 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2218 : NormalSpace (sp46) :=
  propLogic178 _ _ fact1632 fact1632 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2219 : CompletelyNormalSpace (sp46) :=
  propLogic178 _ _ fact1631 fact1631 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2220 : ¬(PerfectlyNormalSpace (sp46)) :=
  propLogic179 _ _ fact1635 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2221 : ¬(PreconnectedSpace (sp46)) :=
  have _h4593 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  have _h4594 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2222 : ¬(TopologyByExample.PathPreconnectedSpace (sp46)) :=
  have _h4597 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  have _h4598 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2223 : ¬(TopologyByExample.ArcConnectedSpace (sp46)) :=
  propLogic0 _ _ fact2222 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2224 : LocallyConnectedSpace (sp46) :=
  propLogic178 _ _ fact1646 fact1646 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2225 : ¬(LocallyPathConnectedSpace (sp46)) :=
  propLogic179 _ _ fact1650 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2226 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp46)) :=
  propLogic179 _ _ fact2189 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2227 : ¬(TopologyByExample.BiconnectedSpace (sp46)) :=
  propLogic0 _ _ fact2221 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2228 : ¬(TopologyByExample.HasDispersionPoint (sp46)) :=
  propLogic8 _ _ _ fact2224 fact2222 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp46)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2229 : ¬(TopologyByExample.StronglyConnectedSpace (sp46)) :=
  have _h4613 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  have _h4614 : Nonempty TopologyByExample.LongLexicographicRay := condition1617
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2230 : TopologyByExample.TotallyPathDisconnectedSpace (sp46) :=
  propLogic178 _ _ fact1615 fact1615 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2231 : ¬(TotallyDisconnectedSpace (sp46)) :=
  propLogic179 _ _ fact2196 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2232 : ¬(TotallySeparatedSpace (sp46)) :=
  propLogic179 _ _ fact2198 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2233 : ¬(ZeroDimensionalSpace (sp46)) :=
  propLogic179 _ _ fact2200 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2234 : ¬(TopologyByExample.ScatteredSpace (sp46)) :=
  propLogic179 _ _ fact2202 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2235 : ¬(DiscreteTopology (sp46)) :=
  propLogic179 _ _ fact1649 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2236 : ¬(TopologicalSpace.MetrizableSpace (sp46)) :=
  propLogic179 _ _ fact1648 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2237 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp46)) :=
  propLogic179 _ _ fact2206 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2238 : TopologyByExample.CountablyMetacompactSpace (sp46) :=
  propLogic178 _ _ fact1667 fact1667 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2239 : ¬(CompactSpace (sp46)) :=
  propLogic179 _ _ fact1639 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2240 : ¬(ParacompactSpace (sp46)) :=
  propLogic179 _ _ fact1670 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := (TopologyByExample.LongLexicographicRay)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2241 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.LongLexicographicProduct) :=
  propLogic1 _ _ fact1584 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.LongLexicographicProduct)))

private theorem fact2242 : ¬(IndiscreteTopology TopologyByExample.LongLexicographicProduct) :=
  propLogic0 _ _ fact1580 (fun _ ↦ «conditional_rule.indiscrete-perfectly-normal» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2243 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LongLexicographicProduct) :=
  propLogic48 _ _ _ fact1570 fact2242 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.LongLexicographicProduct)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2244 : TopologyByExample.HasClosedPoint
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    :=
  propLogic133 _ _ Shared00.fact602 Shared00.fact602 (fun _ _ ↦
    «conditional_rule.product-has-closed-point» (X := (TopologyByExample.LexicographicHilbertCube))
    (Y := (TopologyByExample.LexicographicHilbertCube)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2245 : T0Space (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact2169 Shared02.fact1015 («conditional_rule.wedge-t0»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2246 : T1Space (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact1616 Shared02.fact1016 («conditional_rule.wedge-t1»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2247 : T2Space (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact1625 Shared02.fact1012 («conditional_rule.wedge-t2»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2248 : T25Space (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact2173 Shared02.fact1019
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2249 : TopologyByExample.FunctionallyHausdorffSpace (sp10) :=
  propLogic185 _ _ _ _ _ fact1618 fact2244 fact2175 Shared02.fact1004
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2250 : RegularSpace (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact1627 Shared02.fact1014
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2251 : CompletelyRegularSpace (sp10) :=
  propLogic185 _ _ _ _ _ fact1618 fact2244 fact1629 Shared02.fact995
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLexicographicRay)) (Y
    := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2252 : NormalSpace (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact1632 Shared02.fact1013
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2253 : ¬(CompletelyNormalSpace (sp10)) :=
  propLogic192 _ _ _ _ _ fact1618 fact2244 Shared02.fact989
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLexicographicRay)) (Y
    := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2254 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact1635 («conditional_rule.wedge-perfectly-normal» (X
    := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2255 : PreconnectedSpace (sp10) :=
  propLogic185 _ _ _ _ _ fact1618 fact2244 fact1637 Shared02.fact997
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2256 : ¬(TopologyByExample.PathPreconnectedSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact1642 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2257 : ¬(TopologyByExample.ArcConnectedSpace (sp10)) :=
  propLogic187 _ _ _ _ _ fact1618 fact2244 fact1644 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2258 : LocallyConnectedSpace (sp10) :=
  propLogic184 _ _ _ _ _ fact1618 fact2244 fact1646 Shared02.fact1011
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLexicographicRay)) (Y
    := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2259 : ¬(LocallyPathConnectedSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact1650
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.LongLexicographicRay)) (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2260 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic186 _ _ _ _ _ fact1618 fact2244 fact2189 («conditional_rule.wedge-locally-arc-connected»
    (X := (TopologyByExample.LongLexicographicRay)) (Y :=
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))

private theorem condition2261 : Nontrivial TopologyByExample.LongLexicographicRay := by
  have h4679 : Nontrivial TopologyByExample.LongLexicographicRay :=
    TopologyByExample.LongLexicographicRayProfile.nontrivial
  exact h4679

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2262 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  have _h4680 : Nontrivial TopologyByExample.LongLexicographicRay := condition2261
  propLogic110 _ _ _ _ _ _ fact1618 fact2244 fact1637 Shared02.fact997 Shared02.fact1010
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.LongLexicographicRay))
    (Y := ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2263 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact2262 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2264 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.LongLexicographicRay) :=
  propLogic10 _ _ _ fact1618 fact1639 (fun _ _ ↦
    «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X :=
    (TopologyByExample.LongLexicographicRay)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09
