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

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := (TopologyByExample.StationaryGraph.SpaceTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPoint) (TopologyByExample.UltrafilterCap.fanPoint)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCap.fanPower) (TopologyByExample.UltrafilterCap.fanPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) ⊕ (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCantorChain) (TopologyByExample.UltrafilterCantorChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.UltrafilterCap.fanPower))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) ⊕ (TopologyByExample.SolomonScattered)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.Telophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := (TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := (TopologyByExample.UltrafilterCap.fanPoint) ⊕
    (TopologyByExample.UltrafilterCap.fanPoint)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := (TopologyByExample.UltrafilterCap.fanPower) ⊕
    (TopologyByExample.UltrafilterCap.fanPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.IndiscreteTailBlowUp ((unitInterval) ×
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterCap.fanPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UltrafilterRudinDowker)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := (TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := (TopologyByExample.RudinDowker.Space) ⊕
    (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := (TopologyByExample.OmegaOne) ⊕ (ℕ →
    (TopologyByExample.TwoLimitSequence))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPoint)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterCap.fanPower)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := TopologyByExample.PathlessCone
    (TopologyByExample.ThomasCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.UniformCone
    (TopologyByExample.UltrafilterRudinDowker)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := (unitInterval) × ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (TopologyByExample.RadialPlane) ⊕
    (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := (TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := TopologyByExample.IndiscreteLoopBlowUp (unitInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := TopologyByExample.IndiscreteTailBlowUp (unitInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := TopologyByExample.ClosedExtension (unitInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (ℚ) ⊕ (TopologyByExample.ThomasCorkscrew.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.OpenExtension (unitInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (unitInterval) × (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (ℚ) ⊕ (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := ℕ → (TopologyByExample.TwoLimitSequence)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (unitInterval) ⊕ (unitInterval)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp52) :=
  propLogic138 _ _ _ Shared01.fact931 Shared02.fact1182 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T1Space (sp52) :=
  propLogic138 _ _ _ Shared01.fact920 Shared02.fact1181 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp52)) :=
  propLogic97 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp52)) :=
  propLogic97 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic97 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact905 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact911 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact909 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact910 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact928 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

private theorem condition10 : Nonempty TopologyByExample.RadialPlane := by
  have h22 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h22

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition11 : Nonempty TopologyByExample.TwoLimitSequence := by
  have h24 : Nonempty TopologyByExample.TwoLimitSequence := ⟨TopologyByExample.TwoLimitSequence.nat
    0⟩
  exact h24

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(PreconnectedSpace (sp52)) :=
  have _h23 : Nonempty TopologyByExample.RadialPlane := condition10
  have _h25 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h28 : Nonempty TopologyByExample.RadialPlane := condition10
  have _h29 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.RadialPlane))
    (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact13 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(ExtremallyDisconnected TopologyByExample.TwoLimitSequence) :=
    TopologyByExample.TwoLimitSequence.not_extremallyDisconnected

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(DiscreteTopology TopologyByExample.TwoLimitSequence) :=
  propLogic0 _ _ fact15 (fun _ ↦ «conditional_rule.discrete-implies-extremally-disconnected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(LocallyConnectedSpace TopologyByExample.TwoLimitSequence) :=
  propLogic39 _ _ _ Shared02.fact1183 fact16 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(LocallyConnectedSpace (sp52)) :=
  propLogic97 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(LocallyPathConnectedSpace TopologyByExample.TwoLimitSequence) :=
  propLogic7 _ _ _ Shared02.fact1184 fact16 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic97 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.TwoLimitSequence) :=
  propLogic39 _ _ _ Shared02.fact1180 fact16 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic97 _ _ _ fact21 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact12 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic12 _ _ _ fact1 fact24 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h54 : Nonempty TopologyByExample.RadialPlane := condition10
  have _h55 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact932 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact934 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact935 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact929 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(DiscreteTopology (sp52)) :=
  propLogic100 _ _ _ Shared01.fact915 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact906 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact907 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(TopologyByExample.CountablyMetacompactSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(CompactSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact903 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(ParacompactSpace (sp52)) :=
  propLogic100 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : T1Space TopologyByExample.UltrafilterCap.fanPower := inferInstance

private theorem condition38 : Nonempty TopologyByExample.UltrafilterCap.fanPower := by
  have h79 : Nonempty TopologyByExample.UltrafilterCap.fanPower := inferInstance
  exact h79

private theorem fact39 : TopologyByExample.HasClosedPoint
    TopologyByExample.UltrafilterCap.fanPower :=
  have _h80 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic3 _ _ fact37 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(T0Space (sp37)) :=
  propLogic47 _ _ fact39 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(T1Space (sp37)) :=
  propLogic1 _ _ fact40 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : ¬(T2Space (sp37)) :=
  propLogic1 _ _ fact41 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(T25Space (sp37)) :=
  propLogic1 _ _ fact42 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp37)) :=
  propLogic0 _ _ fact43 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : T0Space TopologyByExample.UltrafilterCap.fanPower :=
  propLogic3 _ _ fact37 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(T2Space TopologyByExample.UltrafilterCap.fanPower) :=
    TopologyByExample.UltrafilterCap.not_t2

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(T25Space TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic1 _ _ fact46 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(RegularSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic12 _ _ _ fact45 fact47 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(RegularSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact48 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(CompletelyRegularSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact48 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(CompletelyRegularSpace (sp37)) :=
  propLogic44 _ _ _ fact39 fact50 («conditional_rule.indiscrete-loop-blowup-completely-regular» (X
    := (TopologyByExample.UltrafilterCap.fanPower)))

private theorem fact52 : R0Space TopologyByExample.UltrafilterCap.fanPower :=
  propLogic3 _ _ fact37 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(NormalSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic39 _ _ _ fact52 fact50 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(NormalSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact53 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(CompletelyNormalSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact53 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(CompletelyNormalSpace (sp37)) :=
  propLogic44 _ _ _ fact39 fact55 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
    TopologyByExample.UltrafilterCap.not_countablyMetacompact_power_summand

private theorem fact58 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic1 _ _ fact57 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(PerfectlyNormalSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic1 _ _ fact58 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(PerfectlyNormalSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact59 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : PreconnectedSpace TopologyByExample.UltrafilterCap.fanPower :=
  propLogic4 _ _ fact61 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : PreconnectedSpace (sp37) :=
  propLogic43 _ _ _ fact39 fact62 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
    TopologyByExample.UltrafilterCap.not_stronglyConnected_fan

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic11 _ _ _ fact61 fact64 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(TopologyByExample.PathPreconnectedSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact65 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact65 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(TopologyByExample.ArcConnectedSpace (sp37)) :=
  propLogic44 _ _ _ fact39 fact67 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(LocallyConnectedSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic11 _ _ _ fact61 fact64 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(LocallyConnectedSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact69 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(LocallyPathConnectedSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic1 _ _ fact69 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(LocallyPathConnectedSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact71 («conditional_rule.indiscrete-loop-blowup-locally-path-connected»
    (X := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact73 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp37)) :=
  propLogic47 _ _ fact39 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(TopologyByExample.BiconnectedSpace (sp37)) :=
  propLogic24 _ _ fact39 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(TopologyByExample.HasDispersionPoint (sp37)) :=
  propLogic1 _ _ fact74 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(TopologyByExample.StronglyConnectedSpace (sp37)) :=
  propLogic47 _ _ fact39 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp37)) :=
  propLogic47 _ _ fact39 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(TotallyDisconnectedSpace (sp37)) :=
  propLogic0 _ _ fact77 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(TotallySeparatedSpace (sp37)) :=
  propLogic1 _ _ fact78 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(ZeroDimensionalSpace (sp37)) :=
  propLogic47 _ _ fact39 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.ScatteredSpace (sp37)) :=
  propLogic0 _ _ fact40 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(DiscreteTopology (sp37)) :=
  propLogic0 _ _ fact70 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologicalSpace.MetrizableSpace (sp37)) :=
  propLogic0 _ _ fact49 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp37)) :=
  propLogic0 _ _ fact83 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp37)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TopologyByExample.CountablyMetacompactSpace (sp37)) :=
  propLogic44 _ _ _ fact39 fact57 («conditional_rule.indiscrete-loop-blowup-countably-metacompact»
    (X := (TopologyByExample.UltrafilterCap.fanPower)))

private theorem fact86 : ¬(CountablyCompactSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact58 (fun _ ↦ «conditional_rule.countably-compact-implies-countably-paracompact»
    (X := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(CompactSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact86 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(CompactSpace (sp37)) :=
  propLogic44 _ _ _ fact39 fact87 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(ParacompactSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic1 _ _ fact58 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(ParacompactSpace (sp37)) :=
  propLogic46 _ _ _ fact39 fact89 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

private theorem fact91 : TopologyByExample.HasClosedPoint (sp45) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(T0Space (sp15)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(T1Space (sp15)) :=
  propLogic1 _ _ fact92 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : TopologyByExample.PathPreconnectedSpace (sp45) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : TopologyByExample.PathPreconnectedSpace (sp15) :=
  propLogic45 _ _ _ fact91 fact94 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic24 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(T2Space (sp15)) :=
  propLogic10 _ _ _ fact95 fact96 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(T25Space (sp15)) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic0 _ _ fact98 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(RegularSpace (sp45)) :=
  propLogic32 _ _ fact48 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(RegularSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact100 («conditional_rule.indiscrete-tail-blowup-regular» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(CompletelyRegularSpace (sp45)) :=
  propLogic107 _ _ fact50 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic44 _ _ _ fact91 fact102 («conditional_rule.indiscrete-tail-blowup-completely-regular» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : ¬(NormalSpace (sp45)) :=
  propLogic32 _ _ fact53 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(NormalSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact104 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(CompletelyNormalSpace (sp45)) :=
  propLogic32 _ _ fact55 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic44 _ _ _ fact91 fact106 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(PerfectlyNormalSpace (sp45)) :=
  propLogic13 _ _ fact59 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact108 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : PreconnectedSpace (sp45) :=
  propLogic3 _ _ fact94 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : PreconnectedSpace (sp15) :=
  propLogic43 _ _ _ fact91 fact110 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(LocallyConnectedSpace (sp45)) :=
  propLogic32 _ _ fact69 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact112 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(LocallyPathConnectedSpace (sp45)) :=
  propLogic32 _ _ fact71 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact114
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  propLogic24 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact117 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.StronglyConnectedSpace (sp15)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic0 _ _ fact120 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic1 _ _ fact97 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic0 _ _ fact92 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp15)))

private theorem fact125 : ¬(WeaklyLocallyCompactSpace (sp45)) :=
  propLogic107 _ _ fact87 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

private theorem fact126 : ¬(WeaklyLocallyCompactSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact125
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : ¬(DiscreteTopology (sp15)) :=
  propLogic0 _ _ fact126 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic0 _ _ fact101 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic0 _ _ fact128 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TopologyByExample.CountablyMetacompactSpace (sp45)) :=
  propLogic107 _ _ fact57 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic44 _ _ _ fact91 fact130 («conditional_rule.indiscrete-tail-blowup-countably-metacompact»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(CompactSpace (sp45)) :=
  propLogic32 _ _ fact87 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(CompactSpace (sp15)) :=
  propLogic44 _ _ _ fact91 fact132 («conditional_rule.indiscrete-tail-blowup-compact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(ParacompactSpace (sp45)) :=
  propLogic13 _ _ fact89 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(ParacompactSpace (sp15)) :=
  propLogic46 _ _ _ fact91 fact134 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(T0Space (sp14)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(T1Space (sp14)) :=
  propLogic1 _ _ fact136 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(T2Space (sp14)) :=
  propLogic1 _ _ fact137 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : ¬(T25Space (sp14)) :=
  propLogic1 _ _ fact138 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic0 _ _ fact139 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(RegularSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact100 («conditional_rule.indiscrete-loop-blowup-regular» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic44 _ _ _ fact91 fact102 («conditional_rule.indiscrete-loop-blowup-completely-regular» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(NormalSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact104 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic44 _ _ _ fact91 fact106 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact108 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : PreconnectedSpace (sp14) :=
  propLogic43 _ _ _ fact91 fact110 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic45 _ _ _ fact91 fact94 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : TopologyByExample.ArcConnectedSpace (sp45) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : TopologyByExample.ArcConnectedSpace (sp14) :=
  propLogic43 _ _ _ fact91 fact148 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(LocallyConnectedSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact112 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact114
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  propLogic24 _ _ fact91 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact153 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(TopologyByExample.StronglyConnectedSpace (sp14)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic0 _ _ fact156 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic1 _ _ fact157 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic47 _ _ fact91 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic0 _ _ fact136 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp14)))

private theorem fact161 : ¬(WeaklyLocallyCompactSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact125
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(DiscreteTopology (sp14)) :=
  propLogic0 _ _ fact161 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic0 _ _ fact141 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic0 _ _ fact163 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic44 _ _ _ fact91 fact130 («conditional_rule.indiscrete-loop-blowup-countably-metacompact»
    (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(CompactSpace (sp14)) :=
  propLogic44 _ _ _ fact91 fact132 («conditional_rule.indiscrete-loop-blowup-compact» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(ParacompactSpace (sp14)) :=
  propLogic46 _ _ _ fact91 fact134 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : T0Space (sp45) :=
  propLogic105 _ _ fact45 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : T1Space (sp45) :=
  propLogic105 _ _ fact37 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(T2Space (sp45)) :=
  propLogic32 _ _ fact46 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(T25Space (sp45)) :=
  propLogic107 _ _ fact47 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact47 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  propLogic107 _ _ fact172 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact114 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  have _h344 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact175 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h349 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(Subsingleton (sp45)) :=
  propLogic1 _ _ fact175 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp45)) :=
  propLogic48 _ _ _ fact94 fact178 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact46 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  propLogic32 _ _ fact180 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(DiscreteTopology (sp45)) :=
  propLogic0 _ _ fact181 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(TotallyDisconnectedSpace (sp45)) :=
  propLogic9 _ _ _ fact110 fact182 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(TotallySeparatedSpace (sp45)) :=
  propLogic1 _ _ fact170 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(ZeroDimensionalSpace (sp45)) :=
  have _h366 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  have _h369 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact180 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  propLogic32 _ _ fact187 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : T1Space TopologyByExample.UltrafilterRudinDowker :=
    TopologyByExample.UltrafilterRudinDowker.t1Space

private theorem condition190 : Nonempty TopologyByExample.UltrafilterRudinDowker := by
  have h377 : Nonempty TopologyByExample.UltrafilterRudinDowker := inferInstance
  exact h377

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : TopologyByExample.HasClosedPoint
    TopologyByExample.UltrafilterRudinDowker :=
  have _h378 : Nonempty TopologyByExample.UltrafilterRudinDowker := condition190
  propLogic3 _ _ fact189 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(T0Space (sp39)) :=
  propLogic47 _ _ fact191 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(T1Space (sp39)) :=
  propLogic1 _ _ fact192 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(T2Space (sp39)) :=
  propLogic1 _ _ fact193 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(T25Space (sp39)) :=
  propLogic1 _ _ fact194 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic0 _ _ fact195 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : PreirreducibleSpace TopologyByExample.UltrafilterRudinDowker :=
    TopologyByExample.UltrafilterRudinDowker.preirreducibleSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : T0Space TopologyByExample.UltrafilterRudinDowker :=
  propLogic3 _ _ fact189 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterRudinDowker) :=
    TopologyByExample.UltrafilterRudinDowker.not_hasDispersionPoint

private theorem fact200 : ¬(Subsingleton TopologyByExample.UltrafilterRudinDowker) :=
  have _h395 : Nonempty TopologyByExample.UltrafilterRudinDowker := condition190
  propLogic1 _ _ fact199 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.UltrafilterRudinDowker)))

private theorem fact201 : ¬(IndiscreteTopology TopologyByExample.UltrafilterRudinDowker) :=
  propLogic38 _ _ _ fact198 fact200 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(RegularSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic9 _ _ _ fact197 fact201 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(RegularSpace (sp39)) :=
  propLogic46 _ _ _ fact191 fact202 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterRudinDowker :=
  propLogic4 _ _ fact197 (fun _ ↦ «conditional_rule.hyperconnected-implies-strongly-connected» (X
    := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic12 _ _ _ fact204 fact200 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(CompletelyRegularSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic38 _ _ _ fact198 fact205 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic44 _ _ _ fact191 fact206 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.UltrafilterRudinDowker)))

private theorem fact208 : TopologyByExample.PseudocompactSpace
    TopologyByExample.UltrafilterRudinDowker :=
  propLogic3 _ _ fact204 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterRudinDowker) :=
    TopologyByExample.UltrafilterRudinDowker.not_countablyMetacompactSpace

private theorem fact210 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic1 _ _ fact209 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

private theorem fact211 : ¬(CountablyCompactSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic0 _ _ fact210 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

private theorem fact212 : ¬(∀ s : Set TopologyByExample.UltrafilterRudinDowker, s.Infinite → ∃ x,
    AccPt x (𝓟 s)) :=
  propLogic7 _ _ _ fact189 fact211 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(NormalSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic39 _ _ _ fact208 fact212 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(NormalSpace (sp39)) :=
  propLogic46 _ _ _ fact191 fact213 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(CompletelyNormalSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic0 _ _ fact213 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic44 _ _ _ fact191 fact215 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(PerfectlyNormalSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic1 _ _ fact210 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic46 _ _ _ fact191 fact217 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterRudinDowker :=
    TopologyByExample.UltrafilterRudinDowker.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : PreconnectedSpace TopologyByExample.UltrafilterRudinDowker :=
  propLogic4 _ _ fact219 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : PreconnectedSpace (sp39) :=
  propLogic43 _ _ _ fact191 fact220 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterRudinDowker :=
  propLogic36 _ _ _ fact189 fact219 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic2 _ _ _ fact222 fact200 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  propLogic46 _ _ _ fact191 fact223 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic12 _ _ _ fact219 fact200 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic44 _ _ _ fact191 fact225 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : LocallyConnectedSpace TopologyByExample.UltrafilterRudinDowker :=
  propLogic4 _ _ fact197 (fun _ ↦ «conditional_rule.open-sets-meet-locally-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : LocallyConnectedSpace (sp39) :=
  propLogic45 _ _ _ fact191 fact227 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(LocallyPathConnectedSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic11 _ _ _ fact220 fact223 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic46 _ _ _ fact191 fact229
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic47 _ _ fact191 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic24 _ _ fact191 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic1 _ _ fact232 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  propLogic47 _ _ fact191 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp39)) :=
  propLogic47 _ _ fact191 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic0 _ _ fact235 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic1 _ _ fact236 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic47 _ _ fact191 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic0 _ _ fact192 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(DiscreteTopology (sp39)) :=
  propLogic0 _ _ fact238 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic0 _ _ fact203 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic8 _ _ _ fact228 fact230 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic44 _ _ _ fact191 fact209
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(CompactSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic0 _ _ fact211 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(CompactSpace (sp39)) :=
  propLogic44 _ _ _ fact191 fact244 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(ParacompactSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic1 _ _ fact210 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(ParacompactSpace (sp39)) :=
  propLogic46 _ _ _ fact191 fact246 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : T0Space (sp47) :=
  propLogic105 _ _ fact198 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : T1Space (sp47) :=
  propLogic105 _ _ fact189 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(T2Space TopologyByExample.UltrafilterRudinDowker) :=
  propLogic9 _ _ _ fact197 fact200 (fun _ _ ↦
    «conditional_rule.hyperconnected-t2-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(T2Space (sp47)) :=
  propLogic32 _ _ fact250 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(T25Space TopologyByExample.UltrafilterRudinDowker) :=
  propLogic1 _ _ fact250 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(T25Space (sp47)) :=
  propLogic107 _ _ fact252 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic107 _ _ fact205 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(RegularSpace (sp47)) :=
  propLogic32 _ _ fact202 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic107 _ _ fact206 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(NormalSpace (sp47)) :=
  propLogic32 _ _ fact213 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic32 _ _ fact215 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic13 _ _ fact217 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : TopologyByExample.PathPreconnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : PreconnectedSpace (sp47) :=
  propLogic3 _ _ fact260 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : TopologyByExample.ArcConnectedSpace (sp47) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : LocallyConnectedSpace (sp47) :=
  propLogic4 _ _ fact227 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic32 _ _ fact229 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic0 _ _ fact264 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  have _h521 : Nonempty TopologyByExample.UltrafilterRudinDowker := condition190
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact266 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  have _h526 : Nonempty TopologyByExample.UltrafilterRudinDowker := condition190
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(Subsingleton (sp47)) :=
  propLogic1 _ _ fact266 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic48 _ _ _ fact260 fact269 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic0 _ _ fact250 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic32 _ _ fact271 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact272 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic9 _ _ _ fact261 fact273 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact251 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(ZeroDimensionalSpace (sp47)) :=
  have _h543 : Nonempty TopologyByExample.UltrafilterRudinDowker := condition190
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  have _h546 : Nonempty TopologyByExample.UltrafilterRudinDowker := condition190
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(DiscreteTopology TopologyByExample.UltrafilterRudinDowker) :=
  propLogic66 _ _ _ fact220 fact200 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic197 _ _ _ _ fact227 fact222 fact278 (fun _ _ _ ↦
    «conditional_rule.discrete-of-locally-connected-completely-metrizable-totally-path-disconnected»
    (X := (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic32 _ _ fact279 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic107 _ _ fact209 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : ¬(CompactSpace (sp47)) :=
  propLogic32 _ _ fact244 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : ¬(ParacompactSpace (sp47)) :=
  propLogic13 _ _ fact246 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : T0Space (sp32) :=
  propLogic178 _ _ fact45 fact45 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : T1Space (sp32) :=
  propLogic178 _ _ fact37 fact37 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(T2Space (sp32)) :=
  propLogic179 _ _ fact46 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(T25Space (sp32)) :=
  propLogic179 _ _ fact47 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic179 _ _ fact172 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(RegularSpace (sp32)) :=
  propLogic179 _ _ fact48 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic179 _ _ fact50 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(NormalSpace (sp32)) :=
  propLogic179 _ _ fact53 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic179 _ _ fact55 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic179 _ _ fact59 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(PreconnectedSpace (sp32)) :=
  have _h581 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  have _h582 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(TopologyByExample.PathPreconnectedSpace (sp32)) :=
  have _h585 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  have _h586 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(TopologyByExample.ArcConnectedSpace (sp32)) :=
  propLogic0 _ _ fact295 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(LocallyConnectedSpace (sp32)) :=
  propLogic179 _ _ fact69 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(LocallyPathConnectedSpace (sp32)) :=
  propLogic179 _ _ fact71 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact71 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic179 _ _ fact299 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  propLogic0 _ _ fact294 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact301 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  have _h603 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  have _h604 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCap.fanPower :=
  propLogic36 _ _ _ fact37 fact61 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : TopologyByExample.TotallyPathDisconnectedSpace (sp32) :=
  propLogic178 _ _ fact304 fact304 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCap.fanPower) :=
    TopologyByExample.UltrafilterCap.not_hasDispersionPoint

private theorem fact307 : ¬(Subsingleton TopologyByExample.UltrafilterCap.fanPower) :=
  have _h613 : Nonempty TopologyByExample.UltrafilterCap.fanPower := condition38
  propLogic1 _ _ fact306 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(TotallyDisconnectedSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic9 _ _ _ fact62 fact307 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic179 _ _ fact308 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(TotallySeparatedSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic1 _ _ fact46 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic179 _ _ fact310 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(ZeroDimensionalSpace TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic48 _ _ _ fact45 fact310 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic179 _ _ fact312 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic11 _ _ _ fact61 fact64 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic179 _ _ fact314 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(DiscreteTopology TopologyByExample.UltrafilterCap.fanPower) :=
  propLogic0 _ _ fact180 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(DiscreteTopology (sp32)) :=
  propLogic179 _ _ fact316 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic179 _ _ fact180 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic179 _ _ fact187 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(TopologyByExample.CountablyMetacompactSpace (sp32)) :=
  propLogic179 _ _ fact57 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(CompactSpace (sp32)) :=
  propLogic179 _ _ fact87 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(ParacompactSpace (sp32)) :=
  propLogic179 _ _ fact89 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : T0Space (sp11) :=
  propLogic203 _ _ _ fact39 fact39 fact45 fact45 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : T1Space (sp11) :=
  propLogic203 _ _ _ fact39 fact39 fact37 fact37 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(T2Space (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact46 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(T25Space (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact47 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact172 («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(RegularSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact48 («conditional_rule.wedge-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(CompletelyRegularSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact50 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : ¬(NormalSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact53 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(CompletelyNormalSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact55 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact59 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : PreconnectedSpace (sp11) :=
  propLogic207 _ _ _ fact39 fact39 fact62 fact62 («conditional_rule.wedge-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TopologyByExample.PathPreconnectedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact65 («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact67 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(LocallyConnectedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact69 («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(LocallyPathConnectedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact71 («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact299 («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

private theorem condition339 : Nontrivial TopologyByExample.UltrafilterCap.fanPower := by
  have h676 : Nontrivial TopologyByExample.UltrafilterCap.fanPower := inferInstance
  exact h676

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  have _h677 : Nontrivial TopologyByExample.UltrafilterCap.fanPower := condition339
  propLogic208 _ _ _ _ fact39 fact39 fact62 fact62 fact306
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact340 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact64 («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : TopologyByExample.TotallyPathDisconnectedSpace (sp11) :=
  propLogic203 _ _ _ fact39 fact39 fact304 fact304
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact308 («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact310 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact312 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact314 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(DiscreteTopology (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact316 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact180 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact187 («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(TopologyByExample.CountablyMetacompactSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact57 («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(CompactSpace (sp11)) :=
  propLogic206 _ _ _ fact39 fact39 fact87 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(ParacompactSpace (sp11)) :=
  propLogic205 _ _ _ fact39 fact39 fact89 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPower)) (Y :=
    (TopologyByExample.UltrafilterCap.fanPower)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : T2Space TopologyByExample.SwingleArensLocal :=
    TopologyByExample.SwingleArensLocal.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : T1Space TopologyByExample.SwingleArensLocal :=
  propLogic3 _ _ fact354 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : T0Space TopologyByExample.SwingleArensLocal :=
  propLogic3 _ _ fact355 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(T25Space TopologyByExample.SwingleArensLocal) :=
    TopologyByExample.SwingleArensLocal.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact357 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(RegularSpace TopologyByExample.SwingleArensLocal) :=
  propLogic12 _ _ _ fact356 fact357 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(CompletelyRegularSpace TopologyByExample.SwingleArensLocal) :=
  propLogic38 _ _ _ fact356 fact358 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SwingleArensLocal)))

private theorem fact361 : R0Space TopologyByExample.SwingleArensLocal :=
  propLogic3 _ _ fact355 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(NormalSpace TopologyByExample.SwingleArensLocal) :=
  propLogic39 _ _ _ fact361 fact360 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(CompletelyNormalSpace TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact362 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleArensLocal) :=
    TopologyByExample.SwingleArensLocal.not_countablyMetacompactSpace

private theorem fact365 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.SwingleArensLocal) :=
  propLogic1 _ _ fact364 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(PerfectlyNormalSpace TopologyByExample.SwingleArensLocal) :=
  propLogic1 _ _ fact365 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : TopologyByExample.BiconnectedSpace TopologyByExample.SwingleArensLocal
    := TopologyByExample.SwingleArensLocal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : PreconnectedSpace TopologyByExample.SwingleArensLocal :=
  propLogic4 _ _ fact367 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleArensLocal) :=
    TopologyByExample.SwingleArensLocal.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwingleArensLocal) :=
  propLogic11 _ _ _ fact367 fact369 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact370 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(LocallyConnectedSpace TopologyByExample.SwingleArensLocal) :=
  propLogic11 _ _ _ fact367 fact369 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(LocallyPathConnectedSpace TopologyByExample.SwingleArensLocal) :=
  propLogic1 _ _ fact372 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact373 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleArensLocal) :=
    TopologyByExample.SwingleArensLocal.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleArensLocal :=
  propLogic41 _ _ _ fact367 fact354 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SwingleArensLocal)))

private theorem condition377 : Nonempty TopologyByExample.SwingleArensLocal := by
  have h741 : Nonempty TopologyByExample.SwingleArensLocal :=
    TopologyByExample.SwingleArensLocal.nonempty
  exact h741

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(Subsingleton TopologyByExample.SwingleArensLocal) :=
  have _h742 : Nonempty TopologyByExample.SwingleArensLocal := condition377
  propLogic1 _ _ fact375 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TotallyDisconnectedSpace TopologyByExample.SwingleArensLocal) :=
  propLogic9 _ _ _ fact368 fact378 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TotallySeparatedSpace TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact357 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(ZeroDimensionalSpace TopologyByExample.SwingleArensLocal) :=
  propLogic48 _ _ _ fact356 fact380 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.SwingleArensLocal) :=
  propLogic11 _ _ _ fact367 fact369 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(DiscreteTopology TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact372 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact366 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleArensLocal) :=
  propLogic0 _ _ fact384 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(CompactSpace TopologyByExample.SwingleArensLocal) :=
  propLogic188 _ _ _ _ fact354 fact367 fact378 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(ParacompactSpace TopologyByExample.SwingleArensLocal) :=
  propLogic1 _ _ fact365 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.SwingleArensLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : T25Space TopologyByExample.SwingleScottLocal :=
    TopologyByExample.SwingleScottLocal.t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : T2Space TopologyByExample.SwingleScottLocal :=
  propLogic3 _ _ fact388 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : T1Space TopologyByExample.SwingleScottLocal :=
  propLogic3 _ _ fact389 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : T0Space TopologyByExample.SwingleScottLocal :=
  propLogic3 _ _ fact390 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwingleScottLocal) :=
    TopologyByExample.SwingleScottLocal.not_functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : ¬(RegularSpace TopologyByExample.SwingleScottLocal) :=
    TopologyByExample.SwingleScottLocal.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(CompletelyRegularSpace TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact393 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : R0Space TopologyByExample.SwingleScottLocal :=
  propLogic3 _ _ fact390 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(NormalSpace TopologyByExample.SwingleScottLocal) :=
  propLogic39 _ _ _ fact395 fact394 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : ¬(CompletelyNormalSpace TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact396 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwingleScottLocal) :=
    TopologyByExample.SwingleScottLocal.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.SwingleScottLocal) :=
  propLogic1 _ _ fact398 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(PerfectlyNormalSpace TopologyByExample.SwingleScottLocal) :=
  propLogic1 _ _ fact399 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : TopologyByExample.BiconnectedSpace TopologyByExample.SwingleScottLocal
    := TopologyByExample.SwingleScottLocal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : PreconnectedSpace TopologyByExample.SwingleScottLocal :=
  propLogic4 _ _ fact401 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwingleScottLocal) :=
    TopologyByExample.SwingleScottLocal.not_stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwingleScottLocal) :=
  propLogic11 _ _ _ fact401 fact403 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact404 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(LocallyConnectedSpace TopologyByExample.SwingleScottLocal) :=
  propLogic11 _ _ _ fact401 fact403 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(LocallyPathConnectedSpace TopologyByExample.SwingleScottLocal) :=
  propLogic1 _ _ fact406 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact407 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwingleScottLocal) :=
    TopologyByExample.SwingleScottLocal.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwingleScottLocal :=
  propLogic41 _ _ _ fact401 fact389 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SwingleScottLocal)))

private theorem condition411 : Nonempty TopologyByExample.SwingleScottLocal := by
  have h795 : Nonempty TopologyByExample.SwingleScottLocal :=
    TopologyByExample.SwingleScottLocal.nonempty
  exact h795

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(Subsingleton TopologyByExample.SwingleScottLocal) :=
  have _h796 : Nonempty TopologyByExample.SwingleScottLocal := condition411
  propLogic1 _ _ fact409 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TotallyDisconnectedSpace TopologyByExample.SwingleScottLocal) :=
  propLogic9 _ _ _ fact402 fact412 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(TotallySeparatedSpace TopologyByExample.SwingleScottLocal) :=
  propLogic1 _ _ fact392 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(ZeroDimensionalSpace TopologyByExample.SwingleScottLocal) :=
  propLogic1 _ _ fact394 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.SwingleScottLocal) :=
  propLogic11 _ _ _ fact401 fact403 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact393 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(DiscreteTopology TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact417 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwingleScottLocal) :=
  propLogic0 _ _ fact417 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(CompactSpace TopologyByExample.SwingleScottLocal) :=
  propLogic188 _ _ _ _ fact389 fact401 fact412 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(ParacompactSpace TopologyByExample.SwingleScottLocal) :=
  propLogic1 _ _ fact399 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.SwingleScottLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SwinglePowerLocal :=
    TopologyByExample.SwinglePowerLocal.functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : T25Space TopologyByExample.SwinglePowerLocal :=
  propLogic4 _ _ fact422 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : T2Space TopologyByExample.SwinglePowerLocal :=
  propLogic3 _ _ fact423 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : T1Space TopologyByExample.SwinglePowerLocal :=
  propLogic3 _ _ fact424 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : T0Space TopologyByExample.SwinglePowerLocal :=
  propLogic3 _ _ fact425 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(RegularSpace TopologyByExample.SwinglePowerLocal) :=
    TopologyByExample.SwinglePowerLocal.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(CompletelyRegularSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact427 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : R0Space TopologyByExample.SwinglePowerLocal :=
  propLogic3 _ _ fact425 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(NormalSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic39 _ _ _ fact429 fact428 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(CompletelyNormalSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact430 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SwinglePowerLocal) :=
    TopologyByExample.SwinglePowerLocal.not_countablyMetacompactSpace

private theorem fact433 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.SwinglePowerLocal) :=
  propLogic1 _ _ fact432 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(PerfectlyNormalSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic1 _ _ fact433 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : TopologyByExample.BiconnectedSpace TopologyByExample.SwinglePowerLocal
    := TopologyByExample.SwinglePowerLocal.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : PreconnectedSpace TopologyByExample.SwinglePowerLocal :=
  propLogic4 _ _ fact435 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SwinglePowerLocal) :=
    TopologyByExample.SwinglePowerLocal.not_hasDispersionPoint

private theorem condition438 : Nonempty TopologyByExample.SwinglePowerLocal := by
  have h840 : Nonempty TopologyByExample.SwinglePowerLocal :=
    TopologyByExample.SwinglePowerLocal.nonempty
  exact h840

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(Subsingleton TopologyByExample.SwinglePowerLocal) :=
  have _h841 : Nonempty TopologyByExample.SwinglePowerLocal := condition438
  propLogic1 _ _ fact437 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SwinglePowerLocal) :=
  propLogic12 _ _ _ fact435 fact439 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SwinglePowerLocal) :=
  propLogic7 _ _ _ fact424 fact440 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SwinglePowerLocal) :=
  propLogic66 _ _ _ fact422 fact439 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(LocallyConnectedSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic11 _ _ _ fact435 fact442 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(LocallyPathConnectedSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic1 _ _ fact443 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact427 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(DiscreteTopology TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact445 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SwinglePowerLocal) :=
  propLogic9 _ _ _ fact435 fact446 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SwinglePowerLocal :=
  propLogic41 _ _ _ fact435 fact424 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TotallyDisconnectedSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic9 _ _ _ fact436 fact439 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TotallySeparatedSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic1 _ _ fact449 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(ZeroDimensionalSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic1 _ _ fact428 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(TopologyByExample.ScatteredSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic11 _ _ _ fact435 fact442 (fun _ _ ↦
    «conditional_rule.biconnected-scattered-implies-strongly-connected» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact445 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(CountablyCompactSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact433 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(CompactSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic0 _ _ fact454 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(ParacompactSpace TopologyByExample.SwinglePowerLocal) :=
  propLogic1 _ _ fact433 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.SwinglePowerLocal)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : T1Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : T0Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
  propLogic3 _ _ fact457 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(T2Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.not_t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(T25Space
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic1 _ _ fact459 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact460 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(RegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic12 _ _ _ fact458 fact460 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(CompletelyRegularSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact462 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.stronglyConnectedSpace

private theorem fact465 : TopologyByExample.PseudocompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
  propLogic3 _ _ fact464 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.not_countablyMetacompactSpace

private theorem fact467 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic1 _ _ fact466 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(CountablyCompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact467 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(∀ s : Set
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals, s.Infinite
    → ∃ x, AccPt x (𝓟 s)) :=
  propLogic7 _ _ _ fact457 fact468 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) (h2 :=
    h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(NormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic39 _ _ _ fact465 fact469 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(CompletelyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact470 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(PerfectlyNormalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic1 _ _ fact467 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : PreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
  propLogic3 _ _ fact464 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : TopologyByExample.BiconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
  propLogic36 _ _ _ fact457 fact474 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.not_hasDispersionPoint

private theorem condition477 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals := by
  have h905 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
    inferInstance
  exact h905

private theorem fact478 : ¬(Subsingleton
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  have _h906 : Nonempty
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals :=
    condition477
  propLogic1 _ _ fact476 (fun _ ↦ «conditional_rule.nonempty-subsingleton-implies-dispersion-point»
    (X := (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic2 _ _ _ fact475 fact478 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic12 _ _ _ fact474 fact478 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(LocallyConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
    T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals.not_locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : ¬(LocallyPathConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic1 _ _ fact481 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact482 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(DiscreteTopology
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact481 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(TotallyDisconnectedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic9 _ _ _ fact473 fact484 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(TotallySeparatedSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic1 _ _ fact459 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(ZeroDimensionalSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic48 _ _ _ fact458 fact486 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic209 _ _ _ _ fact474 fact476 fact481 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)) (h2 :=
    h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact459 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact489 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(CompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic0 _ _ fact468 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(ParacompactSpace
    TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals) :=
  propLogic1 _ _ fact467 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.T1NonLocallyConnectedBiconnected.UltrafilterDoubledRudinRationals)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : T2Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : T1Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
  propLogic3 _ _ fact493 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : T0Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
  propLogic3 _ _ fact494 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(T25Space TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.not_t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact496 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic12 _ _ _ fact495 fact496 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic38 _ _ _ fact495 fact497 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : TopologyByExample.PseudocompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
  propLogic3 _ _ fact500 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.not_countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic1 _ _ fact502 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(CountablyCompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact503 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(∀ s : Set TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin,
    s.Infinite → ∃ x, AccPt x (𝓟 s)) :=
  propLogic7 _ _ _ fact494 fact504 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(NormalSpace TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)
    :=
  propLogic39 _ _ _ fact501 fact505 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact506 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic1 _ _ fact503 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
  propLogic3 _ _ fact500 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(Subsingleton
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic12 _ _ _ fact510 fact511 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic7 _ _ _ fact493 fact512 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic54 _ _ _ _ fact510 fact493 fact511 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic1 _ _ fact514 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic35 _ _ _ _ fact509 fact493 fact512 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin :=
  propLogic41 _ _ _ fact510 fact493 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic9 _ _ _ fact509 fact511 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact496 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic48 _ _ _ fact495 fact520 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic209 _ _ _ _ fact510 fact517 fact514 (fun _ h2 _ ↦
    «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic236 _ _ _ _ fact493 fact510 fact511 (fun _ _ _ ↦
    «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : ¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact523 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact508 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic0 _ _ fact525 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic188 _ _ _ _ fact493 fact510 fact511 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin) :=
  propLogic1 _ _ fact503 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeNonUrysohnRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : T25Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin
    := TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.t25Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : T2Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  propLogic3 _ _ fact529 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : T1Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  propLogic3 _ _ fact530 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : T0Space TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  propLogic3 _ _ fact531 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(Subsingleton
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic12 _ _ _ fact533 fact534 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(RegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.not_regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic0 _ _ fact536 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : TopologyByExample.PseudocompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  propLogic3 _ _ fact533 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.not_countablyMetacompactSpace

private theorem fact540 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic1 _ _ fact539 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

private theorem fact541 : ¬(CountablyCompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic0 _ _ fact540 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

private theorem fact542 : ¬(∀ s : Set
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin, s.Infinite → ∃ x, AccPt x (𝓟
    s)) :=
  propLogic7 _ _ _ fact531 fact541 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(NormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic39 _ _ _ fact538 fact542 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : ¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic0 _ _ fact543 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic1 _ _ fact540 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : PreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  propLogic3 _ _ fact533 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic12 _ _ _ fact547 fact534 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic7 _ _ _ fact530 fact548 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic54 _ _ _ _ fact547 fact530 fact534 (fun _ _ _ ↦
    «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic1 _ _ fact550 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic35 _ _ _ _ fact546 fact530 fact548 (fun _ _ _ ↦
    «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin :=
  propLogic41 _ _ _ fact547 fact530 (fun _ _ ↦
    «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic9 _ _ _ fact546 fact534 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic1 _ _ fact535 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic1 _ _ fact537 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic8 _ _ _ fact531 fact555 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic0 _ _ fact536 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(DiscreteTopology
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic0 _ _ fact559 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic0 _ _ fact559 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(CompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic188 _ _ _ _ fact530 fact547 fact534 (fun _ _ _ ↦
    «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(ParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin) :=
  propLogic1 _ _ fact540 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeIrregularLatticeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : T1Space TopologyByExample.UltrafilterCorkscrewTreeRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.t1Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : T0Space TopologyByExample.UltrafilterCorkscrewTreeRudin :=
  propLogic3 _ _ fact564 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : RegularSpace TopologyByExample.UltrafilterCorkscrewTreeRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : T25Space TopologyByExample.UltrafilterCorkscrewTreeRudin :=
  propLogic36 _ _ _ fact565 fact566 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : T2Space TopologyByExample.UltrafilterCorkscrewTreeRudin :=
  propLogic3 _ _ fact567 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.stronglyConnectedSpace

private theorem fact570 : ¬(Subsingleton TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.not_subsingleton

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic12 _ _ _ fact569 fact570 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic38 _ _ _ fact565 fact571 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

private theorem fact573 : R0Space TopologyByExample.UltrafilterCorkscrewTreeRudin :=
  propLogic3 _ _ fact564 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(NormalSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic39 _ _ _ fact573 fact572 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(CompletelyNormalSpace TopologyByExample.UltrafilterCorkscrewTreeRudin)
    :=
  propLogic0 _ _ fact574 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.not_countablyMetacompactSpace

private theorem fact577 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic1 _ _ fact576 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(PerfectlyNormalSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic1 _ _ fact577 (fun _ ↦ «conditional_rule.perfectly-normal-implies-countably-paracompact»
    (X := (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : PreconnectedSpace TopologyByExample.UltrafilterCorkscrewTreeRudin :=
  propLogic3 _ _ fact569 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.biconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin :=
  propLogic36 _ _ _ fact564 fact580 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic2 _ _ _ fact581 fact570 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic12 _ _ _ fact580 fact570 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

private theorem fact584 : ¬(IndiscreteTopology TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic38 _ _ _ fact565 fact570 (fun _ _ ↦
    «conditional_rule.indiscrete-t0-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

private theorem fact585 : ¬(PreirreducibleSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic38 _ _ _ fact566 fact584 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : ¬(LocallyConnectedSpace TopologyByExample.UltrafilterCorkscrewTreeRudin)
    :=
  propLogic143 _ _ _ _ fact564 fact580 fact585 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : ¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic11 _ _ _ fact579 fact582 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(DiscreteTopology TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic66 _ _ _ fact579 fact570 (fun _ _ ↦
    «conditional_rule.discrete-connected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic9 _ _ _ fact580 fact588 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
    TopologyByExample.UltrafilterCorkscrewTreeRudin.not_hasDispersionPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic9 _ _ _ fact579 fact570 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TotallySeparatedSpace TopologyByExample.UltrafilterCorkscrewTreeRudin)
    :=
  propLogic1 _ _ fact571 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(ZeroDimensionalSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic1 _ _ fact572 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic8 _ _ _ fact564 fact591 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic0 _ _ fact578 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic0 _ _ fact595 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

private theorem fact597 : ¬(CountablyCompactSpace TopologyByExample.UltrafilterCorkscrewTreeRudin)
    :=
  propLogic0 _ _ fact577 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(CompactSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic0 _ _ fact597 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(ParacompactSpace TopologyByExample.UltrafilterCorkscrewTreeRudin) :=
  propLogic1 _ _ fact577 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.UltrafilterCorkscrewTreeRudin)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic9 _ _ _ fact219 fact278 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(TotallyDisconnectedSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic9 _ _ _ fact220 fact200 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(TotallySeparatedSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic1 _ _ fact250 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(ZeroDimensionalSpace TopologyByExample.UltrafilterRudinDowker) :=
  propLogic9 _ _ _ fact227 fact217 (fun _ _ ↦
    «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterRudinDowker) :=
  propLogic8 _ _ _ fact189 fact601 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.UltrafilterRudinDowker)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : T0Space (sp41) :=
  propLogic138 _ _ _ Shared02.fact1115 Shared02.fact1182 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : T1Space (sp41) :=
  propLogic138 _ _ _ Shared02.fact1105 Shared02.fact1181 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(T2Space (sp41)) :=
  propLogic97 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(T25Space (sp41)) :=
  propLogic97 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic97 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(RegularSpace (sp41)) :=
  propLogic97 _ _ _ Shared02.fact1175 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic97 _ _ _ Shared02.fact1176 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

private theorem fact612 : R0Space TopologyByExample.TwoLimitSequence :=
  propLogic3 _ _ Shared02.fact1181 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(NormalSpace TopologyByExample.TwoLimitSequence) :=
  propLogic39 _ _ _ fact612 Shared02.fact1176 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(NormalSpace (sp41)) :=
  propLogic97 _ _ _ fact613 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

private theorem condition617 : Nonempty TopologyByExample.RudinDowker.Space := by
  have h1140 : Nonempty TopologyByExample.RudinDowker.Space := inferInstance
  exact h1140

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(PreconnectedSpace (sp41)) :=
  have _h1141 : Nonempty TopologyByExample.RudinDowker.Space := condition617
  have _h1142 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  have _h1145 : Nonempty TopologyByExample.RudinDowker.Space := condition617
  have _h1146 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic0 _ _ fact619 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(LocallyConnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1126 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1122 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1123 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  propLogic0 _ _ fact618 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact624 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  have _h1161 : Nonempty TopologyByExample.RudinDowker.Space := condition617
  have _h1162 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : TopologyByExample.TotallyPathDisconnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared02.fact1121 Shared02.fact1184
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : TotallyDisconnectedSpace (sp41) :=
  propLogic138 _ _ _ Shared02.fact1130 Shared02.fact1183
    («conditional_rule.sum-totally-disconnected» (X := (TopologyByExample.RudinDowker.Space)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic97 _ _ _ Shared02.fact1185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(ZeroDimensionalSpace TopologyByExample.TwoLimitSequence) :=
  propLogic48 _ _ _ Shared02.fact1182 Shared02.fact1185 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic97 _ _ _ fact630 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(DiscreteTopology (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1110 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1102 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TopologyByExample.CountablyMetacompactSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(CompactSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1099 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(ParacompactSpace (sp41)) :=
  propLogic100 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : TopologyByExample.ScatteredSpace TopologyByExample.ThomasCorkscrew.Space
    := TopologyByExample.ThomasCorkscrew.scatteredSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : T0Space TopologyByExample.ThomasCorkscrew.Space :=
  propLogic4 _ _ fact639 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : T0Space (sp38) :=
  propLogic138 _ _ _ Shared02.fact1115 fact640 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : RegularSpace TopologyByExample.ThomasCorkscrew.Space := inferInstance

private theorem fact643 : R0Space TopologyByExample.ThomasCorkscrew.Space :=
  propLogic3 _ _ fact642 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : T1Space TopologyByExample.ThomasCorkscrew.Space :=
  propLogic41 _ _ _ fact643 fact640 (fun _ _ ↦ «conditional_rule.r0-t0-implies-t1» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : T1Space (sp38) :=
  propLogic138 _ _ _ Shared02.fact1105 fact644 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : T25Space TopologyByExample.ThomasCorkscrew.Space :=
  propLogic36 _ _ _ fact640 fact642 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : T2Space TopologyByExample.ThomasCorkscrew.Space :=
  propLogic3 _ _ fact646 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : T2Space (sp38) :=
  propLogic138 _ _ _ Shared02.fact1097 fact647 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : T25Space (sp38) :=
  propLogic138 _ _ _ Shared02.fact1131 fact646 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
    TopologyByExample.ThomasCorkscrew.not_functionallyHausdorffSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp38)) :=
  propLogic97 _ _ _ fact650 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : RegularSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact1124 fact642 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(CompletelyRegularSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic38 _ _ _ fact640 fact650 (fun _ _ ↦
    «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(CompletelyRegularSpace (sp38)) :=
  propLogic97 _ _ _ fact653 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : TopologyByExample.MetacompactSpace
    TopologyByExample.ThomasCorkscrew.Space := TopologyByExample.ThomasCorkscrew.metacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ThomasCorkscrew.Space :=
  propLogic3 _ _ fact655 (fun _ ↦ «conditional_rule.metacompact-implies-countably-metacompact» (X
    := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(TopologyByExample.CountablyParacompactSpace
    TopologyByExample.ThomasCorkscrew.Space) :=
    TopologyByExample.ThomasCorkscrew.not_countablyParacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(NormalSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic48 _ _ _ fact656 fact657 (fun _ _ ↦
    «conditional_rule.normal-countably-metacompact-implies-countably-paracompact» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(NormalSpace (sp38)) :=
  propLogic97 _ _ _ fact658 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(CompletelyNormalSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1100 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(PerfectlyNormalSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1101 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition662 : Nonempty TopologyByExample.ThomasCorkscrew.Space := by
  have h1226 : Nonempty TopologyByExample.ThomasCorkscrew.Space := inferInstance
  exact h1226

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(PreconnectedSpace (sp38)) :=
  have _h1225 : Nonempty TopologyByExample.RudinDowker.Space := condition617
  have _h1227 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.RudinDowker.Space))
    (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(TopologyByExample.PathPreconnectedSpace (sp38)) :=
  have _h1230 : Nonempty TopologyByExample.RudinDowker.Space := condition617
  have _h1231 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.ArcConnectedSpace (sp38)) :=
  propLogic0 _ _ fact664 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(LocallyConnectedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1126 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(LocallyPathConnectedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1122 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1123 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologyByExample.BiconnectedSpace (sp38)) :=
  propLogic0 _ _ fact663 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(TopologyByExample.HasDispersionPoint (sp38)) :=
  propLogic1 _ _ fact669 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp38)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(TopologyByExample.StronglyConnectedSpace (sp38)) :=
  have _h1246 : Nonempty TopologyByExample.RudinDowker.Space := condition617
  have _h1247 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : TotallyDisconnectedSpace TopologyByExample.ThomasCorkscrew.Space :=
  propLogic41 _ _ _ fact639 fact644 (fun _ _ ↦
    «conditional_rule.scattered-t1-implies-totally-disconnected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space :=
  propLogic4 _ _ fact672 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : TopologyByExample.TotallyPathDisconnectedSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact1121 fact673 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : TotallyDisconnectedSpace (sp38) :=
  propLogic138 _ _ _ Shared02.fact1130 fact672 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(TotallySeparatedSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic1 _ _ fact650 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(TotallySeparatedSpace (sp38)) :=
  propLogic97 _ _ _ fact676 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(ZeroDimensionalSpace TopologyByExample.ThomasCorkscrew.Space) :=
  propLogic48 _ _ _ fact640 fact676 (fun _ _ ↦
    «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(ZeroDimensionalSpace (sp38)) :=
  propLogic97 _ _ _ fact678 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(TopologyByExample.ScatteredSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1109 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(DiscreteTopology (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1110 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(TopologicalSpace.MetrizableSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1102 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1103 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(TopologyByExample.CountablyMetacompactSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1114 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(CompactSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1099 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(ParacompactSpace (sp38)) :=
  propLogic100 _ _ _ Shared02.fact1127 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.RudinDowker.Space)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : T0Space (sp40) :=
  propLogic138 _ _ _ Shared03.fact512 fact640 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : T0Space (sp12) :=
  propLogic138 _ _ _ fact687 Shared03.fact1132 («conditional_rule.sum-t0» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : T1Space (sp40) :=
  propLogic138 _ _ _ Shared03.fact513 fact644 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : T1Space (sp12) :=
  propLogic138 _ _ _ fact689 Shared03.fact1133 («conditional_rule.sum-t1» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : T2Space (sp40) :=
  propLogic138 _ _ _ Shared03.fact490 fact647 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : T2Space (sp12) :=
  propLogic138 _ _ _ fact691 Shared03.fact1112 («conditional_rule.sum-t2» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : T25Space (sp40) :=
  propLogic138 _ _ _ Shared03.fact514 fact646 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : T25Space (sp12) :=
  propLogic138 _ _ _ fact693 Shared03.fact1135 («conditional_rule.sum-urysohn» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic97 _ _ _ fact650 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic100 _ _ _ fact695 («conditional_rule.sum-functionally-hausdorff» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(RegularSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact486 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(RegularSpace (sp12)) :=
  propLogic100 _ _ _ fact697 («conditional_rule.sum-regular» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : ¬(CompletelyRegularSpace (sp40)) :=
  propLogic100 _ _ _ Shared03.fact495 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic100 _ _ _ fact699 («conditional_rule.sum-completely-regular» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(NormalSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1113 («conditional_rule.sum-normal» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1119 («conditional_rule.sum-completely-normal» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1130 («conditional_rule.sum-perfectly-normal» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition704 : Nonempty TopologyByExample.IrregularLattice := by
  have h1315 : Nonempty TopologyByExample.IrregularLattice :=
    ⟨TopologyByExample.IrregularLattice.corner⟩
  exact h1315

private theorem condition705 : Nonempty (sp40) := by
  have h1316 : Nonempty TopologyByExample.IrregularLattice := condition704
  let : Nonempty TopologyByExample.IrregularLattice := h1316
  have h1314 : Nonempty (sp40) := inferInstance
  exact h1314

private theorem condition706 : Nonempty TopologyByExample.SolomonScattered := by
  have h1318 : Nonempty TopologyByExample.SolomonScattered := inferInstance
  exact h1318

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(PreconnectedSpace (sp12)) :=
  have _h1317 : Nonempty (sp40) := condition705
  have _h1319 : Nonempty TopologyByExample.SolomonScattered := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologyByExample.PathPreconnectedSpace (sp12)) :=
  have _h1322 : Nonempty (sp40) := condition705
  have _h1323 : Nonempty TopologyByExample.SolomonScattered := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(TopologyByExample.ArcConnectedSpace (sp12)) :=
  propLogic0 _ _ fact708 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1127 («conditional_rule.sum-locally-connected» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1128 («conditional_rule.sum-locally-path-connected» (X := (sp40))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1125 («conditional_rule.sum-locally-arc-connected» (X := (sp40))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  propLogic0 _ _ fact707 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact713 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologyByExample.StronglyConnectedSpace (sp12)) :=
  have _h1338 : Nonempty (sp40) := condition705
  have _h1339 : Nonempty TopologyByExample.SolomonScattered := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : TopologyByExample.TotallyPathDisconnectedSpace (sp40) :=
  propLogic138 _ _ _ Shared03.fact509 fact673 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : TopologyByExample.TotallyPathDisconnectedSpace (sp12) :=
  propLogic138 _ _ _ fact716 Shared03.fact1134 («conditional_rule.sum-totally-path-disconnected» (X
    := (sp40)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : TotallyDisconnectedSpace (sp40) :=
  propLogic138 _ _ _ Shared03.fact494 fact672 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : TotallyDisconnectedSpace (sp12) :=
  propLogic138 _ _ _ fact718 Shared03.fact1126 («conditional_rule.sum-totally-disconnected» (X :=
    (sp40)) (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic97 _ _ _ fact676 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic100 _ _ _ fact720 («conditional_rule.sum-totally-separated» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1116 («conditional_rule.sum-zero-dimensional» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : TopologyByExample.ScatteredSpace (sp40) :=
  propLogic138 _ _ _ Shared03.fact492 fact639 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.IrregularLattice)) (Y := (TopologyByExample.ThomasCorkscrew.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : TopologyByExample.ScatteredSpace (sp12) :=
  propLogic138 _ _ _ fact723 Shared03.fact1115 («conditional_rule.sum-scattered» (X := (sp40)) (Y
    := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(DiscreteTopology (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1123 («conditional_rule.sum-discrete» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1117 («conditional_rule.sum-metrizable» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1118 («conditional_rule.sum-completely-metrizable» (X := (sp40))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.CountablyMetacompactSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X := (sp40))
    (Y := (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(CompactSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1114 («conditional_rule.sum-compact» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(ParacompactSpace (sp12)) :=
  propLogic97 _ _ _ Shared03.fact1129 («conditional_rule.sum-paracompact» (X := (sp40)) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : T0Space ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact640 Shared03.fact1152 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : T0Space (sp16) :=
  propLogic138 _ _ _ fact731 Shared03.fact1132 («conditional_rule.sum-t0» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : T1Space ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact644 Shared03.fact1165 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : T1Space (sp16) :=
  propLogic138 _ _ _ fact733 Shared03.fact1133 («conditional_rule.sum-t1» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : T2Space ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact647 Shared03.fact1141 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : T2Space (sp16) :=
  propLogic138 _ _ _ fact735 Shared03.fact1112 («conditional_rule.sum-t2» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

private theorem fact737 : T25Space ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact646 Shared03.fact1173 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : T25Space (sp16) :=
  propLogic138 _ _ _ fact737 Shared03.fact1135 («conditional_rule.sum-urysohn» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) :=
  propLogic68 _ _ _ fact650 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic100 _ _ _ fact739 («conditional_rule.sum-functionally-hausdorff» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : RegularSpace ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact642 Shared03.fact1143 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : RegularSpace (sp16) :=
  propLogic138 _ _ _ fact741 Shared03.fact1131 («conditional_rule.sum-regular» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(CompletelyRegularSpace ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne))) :=
  propLogic68 _ _ _ fact653 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic100 _ _ _ fact743 («conditional_rule.sum-completely-regular» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(NormalSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1113 («conditional_rule.sum-normal» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1119 («conditional_rule.sum-completely-normal» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1130 («conditional_rule.sum-perfectly-normal» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

private theorem condition748 : Nonempty ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) := by
  have h1407 : Nonempty TopologyByExample.ThomasCorkscrew.Space := condition662
  let : Nonempty TopologyByExample.ThomasCorkscrew.Space := h1407
  have h1406 : Nonempty ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))
    := inferInstance
  exact h1406

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(PreconnectedSpace (sp16)) :=
  have _h1408 : Nonempty ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))
    := condition748
  have _h1409 : Nonempty TopologyByExample.SolomonScattered := condition706
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(TopologyByExample.PathPreconnectedSpace (sp16)) :=
  have _h1412 : Nonempty ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))
    := condition748
  have _h1413 : Nonempty TopologyByExample.SolomonScattered := condition706
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(TopologyByExample.ArcConnectedSpace (sp16)) :=
  propLogic0 _ _ fact750 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(LocallyConnectedSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1127 («conditional_rule.sum-locally-connected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1128 («conditional_rule.sum-locally-path-connected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1125 («conditional_rule.sum-locally-arc-connected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic0 _ _ fact749 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact755 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  have _h1428 : Nonempty ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))
    := condition748
  have _h1429 : Nonempty TopologyByExample.SolomonScattered := condition706
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

private theorem fact758 : TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact673 Shared03.fact1170 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : TopologyByExample.TotallyPathDisconnectedSpace (sp16) :=
  propLogic138 _ _ _ fact758 Shared03.fact1134 («conditional_rule.sum-totally-path-disconnected» (X
    := ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : TotallyDisconnectedSpace ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact672 Shared03.fact1168 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : TotallyDisconnectedSpace (sp16) :=
  propLogic138 _ _ _ fact760 Shared03.fact1126 («conditional_rule.sum-totally-disconnected» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : ¬(TotallySeparatedSpace ((TopologyByExample.ThomasCorkscrew.Space) ⊕
    (TopologyByExample.OmegaOne))) :=
  propLogic68 _ _ _ fact676 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic100 _ _ _ fact762 («conditional_rule.sum-totally-separated» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1116 («conditional_rule.sum-zero-dimensional» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : TopologyByExample.ScatteredSpace
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne)) :=
  propLogic137 _ _ _ fact639 Shared03.fact1151 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.ThomasCorkscrew.Space)) (Y := (TopologyByExample.OmegaOne)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : TopologyByExample.ScatteredSpace (sp16) :=
  propLogic138 _ _ _ fact765 Shared03.fact1115 («conditional_rule.sum-scattered» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(DiscreteTopology (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1123 («conditional_rule.sum-discrete» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1117 («conditional_rule.sum-metrizable» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1118 («conditional_rule.sum-completely-metrizable» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1121 («conditional_rule.sum-countably-metacompact» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(CompactSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1114 («conditional_rule.sum-compact» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(ParacompactSpace (sp16)) :=
  propLogic97 _ _ _ Shared03.fact1129 («conditional_rule.sum-paracompact» (X :=
    ((TopologyByExample.ThomasCorkscrew.Space) ⊕ (TopologyByExample.OmegaOne))) (Y :=
    (TopologyByExample.SolomonScattered)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : TopologyByExample.ScatteredSpace
    TopologyByExample.StationaryGraph.SpaceTS := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : T0Space TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic4 _ _ fact773 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : T0Space (sp8) :=
  propLogic158 _ _ _ fact774 Shared02.fact1167 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : T2Space TopologyByExample.StationaryGraph.SpaceTS := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : T1Space TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic3 _ _ fact776 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : T1Space (sp8) :=
  propLogic158 _ _ _ fact777 Shared02.fact1168 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : T2Space (sp8) :=
  propLogic158 _ _ _ fact776 Shared02.fact1169 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : TotallySeparatedSpace TopologyByExample.StationaryGraph.SpaceTS :=
    inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : T25Space TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic4 _ _ fact780 (fun _ ↦ «conditional_rule.totally-separated-implies-urysohn» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : T25Space (sp8) :=
  propLogic158 _ _ _ fact781 Shared02.fact1173 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic3 _ _ fact780 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : TopologyByExample.FunctionallyHausdorffSpace (sp8) :=
  propLogic158 _ _ _ fact783 Shared02.fact1162 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : NormalSpace TopologyByExample.StationaryGraph.SpaceTS := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : R0Space TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic3 _ _ fact777 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : CompletelyRegularSpace TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic5 _ _ _ fact785 fact786 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : RegularSpace TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic4 _ _ fact787 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : RegularSpace (sp8) :=
  propLogic158 _ _ _ fact788 Shared02.fact1165 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : CompletelyRegularSpace (sp8) :=
  propLogic158 _ _ _ fact787 Shared02.fact1160 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : NormalSpace (sp8) :=
  propLogic158 _ _ _ fact785 Shared02.fact1163 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic157 _ _ _ Shared02.fact1159 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic157 _ _ _ Shared02.fact1164 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

private theorem condition794 : Nonempty TopologyByExample.StationaryGraph.SpaceTS := by
  have h1496 : Nonempty TopologyByExample.StationaryGraph.SpaceTS := inferInstance
  exact h1496

private theorem condition795 : Nonempty TopologyByExample.Balogh.Space := by
  have h1499 : Nonempty TopologyByExample.Balogh.Space := inferInstance
  exact h1499

private theorem condition796 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := by
  have h1500 : Nonempty TopologyByExample.Balogh.Space := condition795
  let : Nonempty TopologyByExample.Balogh.Space := h1500
  have h1498 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := inferInstance
  exact h1498

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(PreconnectedSpace (sp8)) :=
  have _h1497 : Nonempty TopologyByExample.StationaryGraph.SpaceTS := condition794
  have _h1501 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := condition796
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(TopologyByExample.PathPreconnectedSpace (sp8)) :=
  have _h1504 : Nonempty TopologyByExample.StationaryGraph.SpaceTS := condition794
  have _h1505 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := condition796
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(TopologyByExample.ArcConnectedSpace (sp8)) :=
  propLogic0 _ _ fact798 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : TotallyDisconnectedSpace TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic3 _ _ fact780 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(ZeroDimensionalSpace TopologyByExample.StationaryGraph.SpaceTS) :=
    TopologyByExample.StationaryGraph.SpaceTS.not_zeroDimensionalSpace

private theorem fact802 : ¬(DiscreteTopology TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic0 _ _ fact801 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

private theorem fact803 : ¬(LocallyConnectedSpace TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic39 _ _ _ fact800 fact802 (fun _ _ ↦
    «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(LocallyConnectedSpace (sp8)) :=
  propLogic159 _ _ _ fact803 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : ¬(LocallyPathConnectedSpace TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic1 _ _ fact803 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic159 _ _ _ fact805 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic39 _ _ _ fact773 fact802 (fun _ _ ↦
    «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic159 _ _ _ fact807 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  propLogic0 _ _ fact797 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact809 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(TopologyByExample.StronglyConnectedSpace (sp8)) :=
  have _h1530 : Nonempty TopologyByExample.StationaryGraph.SpaceTS := condition794
  have _h1531 : Nonempty ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)) := condition796
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.StationaryGraph.SpaceTS :=
  propLogic4 _ _ fact800 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : TopologyByExample.TotallyPathDisconnectedSpace (sp8) :=
  propLogic158 _ _ _ fact812 Shared02.fact1171 («conditional_rule.sum-totally-path-disconnected» (X
    := (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : TotallyDisconnectedSpace (sp8) :=
  propLogic158 _ _ _ fact800 Shared02.fact1170 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : TotallySeparatedSpace (sp8) :=
  propLogic158 _ _ _ fact780 Shared02.fact1172 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic159 _ _ _ fact801 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : TopologyByExample.ScatteredSpace (sp8) :=
  propLogic158 _ _ _ fact773 Shared02.fact1166 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : ¬(DiscreteTopology (sp8)) :=
  propLogic159 _ _ _ fact802 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic12 _ _ _ fact773 fact801 (fun _ _ ↦
    «conditional_rule.scattered-metrizable-implies-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic159 _ _ _ fact819 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

private theorem fact821 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic0 _ _ fact819 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic159 _ _ _ fact821 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  propLogic157 _ _ _ Shared02.fact1161 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : ¬(ParacompactSpace TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic145 _ _ _ _ fact776 fact773 fact801 (fun _ _ _ ↦
    «conditional_rule.paracompact-t2-scattered-implies-zero-dimensional» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(CompactSpace TopologyByExample.StationaryGraph.SpaceTS) :=
  propLogic0 _ _ fact824 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(CompactSpace (sp8)) :=
  propLogic159 _ _ _ fact825 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(ParacompactSpace (sp8)) :=
  propLogic159 _ _ _ fact824 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.StationaryGraph.SpaceTS)) (Y := ((OnePoint (TopologyByExample.MADPsiSpace))
    ⊕ (TopologyByExample.Balogh.Space))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : T0Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact182 Shared02.fact1182 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : T1Space (sp53) :=
  propLogic138 _ _ _ Shared03.fact173 Shared02.fact1181 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(T2Space (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1177 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(T25Space (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1178 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic97 _ _ _ Shared02.fact1179 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(RegularSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact162 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(CompletelyRegularSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact168 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(NormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact166 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact167 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact180 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

private theorem condition838 : Nonempty TopologyByExample.HalfDisc := by
  have h1586 : Nonempty TopologyByExample.HalfDisc := inferInstance
  exact h1586

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(PreconnectedSpace (sp53)) :=
  have _h1587 : Nonempty TopologyByExample.HalfDisc := condition838
  have _h1588 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h1591 : Nonempty TopologyByExample.HalfDisc := condition838
  have _h1592 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.HalfDisc)) (Y
    := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact840 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic97 _ _ _ fact17 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic97 _ _ _ fact19 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic97 _ _ _ fact21 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact839 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact184 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic12 _ _ _ fact829 fact846 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h1609 : Nonempty TopologyByExample.HalfDisc := condition838
  have _h1610 : Nonempty TopologyByExample.TwoLimitSequence := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.HalfDisc))
    (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact183 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact185 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact186 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact181 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(DiscreteTopology (sp53)) :=
  propLogic100 _ _ _ Shared03.fact172 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact163 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact164 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : CompactSpace TopologyByExample.TwoLimitSequence :=
    TopologyByExample.TwoLimitSequence.instCompactSpace

private theorem fact857 : CountablyCompactSpace TopologyByExample.TwoLimitSequence :=
  propLogic4 _ _ fact856 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.TwoLimitSequence)))

private theorem fact858 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.TwoLimitSequence :=
  propLogic4 _ _ fact857 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.TwoLimitSequence :=
  propLogic3 _ _ fact858 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : TopologyByExample.CountablyMetacompactSpace (sp53) :=
  propLogic138 _ _ _ Shared03.fact170 fact859 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(CompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact160 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(ParacompactSpace (sp53)) :=
  propLogic100 _ _ _ Shared03.fact179 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : T0Space (sp57) :=
  propLogic138 _ _ _ Shared02.fact839 Shared01.fact727 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : T1Space (sp57) :=
  propLogic138 _ _ _ Shared02.fact799 Shared03.fact371 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : T2Space (sp57) :=
  propLogic138 _ _ _ Shared02.fact798 Shared03.fact370 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(T25Space (sp57)) :=
  propLogic100 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact484 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(RegularSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(CompletelyRegularSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact808 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(NormalSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact809 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(CompletelyNormalSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact810 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(PerfectlyNormalSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact492 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

private theorem condition873 : Nonempty TopologyByExample.KirchSpace := by
  have h1659 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h1659

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition874 : Nonempty TopologyByExample.WarsawCircle := by
  have h1661 : Nonempty TopologyByExample.WarsawCircle := inferInstance
  exact h1661

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(PreconnectedSpace (sp57)) :=
  have _h1660 : Nonempty TopologyByExample.KirchSpace := condition873
  have _h1662 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h1665 : Nonempty TopologyByExample.KirchSpace := condition873
  have _h1666 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact876 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(LocallyConnectedSpace (sp57)) :=
  propLogic97 _ _ _ Shared03.fact390 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(LocallyPathConnectedSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact828 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact824 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic0 _ _ fact875 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  propLogic97 _ _ _ Shared01.fact707 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic12 _ _ _ fact864 fact882 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(TopologyByExample.StronglyConnectedSpace (sp57)) :=
  have _h1683 : Nonempty TopologyByExample.KirchSpace := condition873
  have _h1684 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(TotallyDisconnectedSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact496 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(TotallySeparatedSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact497 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(ZeroDimensionalSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact498 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  propLogic100 _ _ _ Shared02.fact836 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(DiscreteTopology (sp57)) :=
  propLogic100 _ _ _ Shared02.fact823 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact472 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact473 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : TopologyByExample.CountablyMetacompactSpace (sp57) :=
  propLogic138 _ _ _ Shared01.fact481 Shared03.fact387
    («conditional_rule.sum-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(CompactSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(ParacompactSpace (sp57)) :=
  propLogic100 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : TopologyByExample.HasClosedPoint (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic25 _ («conditional_rule.pathless-cone-has-closed-point» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic64 _ _ Shared02.fact1182 («conditional_rule.pathless-cone-t0» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : T0Space (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact182 fact896
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic64 _ _ Shared02.fact1181 («conditional_rule.pathless-cone-t1» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : T1Space (sp6) :=
  propLogic72 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact173 fact898
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic28 _ _ Shared02.fact1177 («conditional_rule.pathless-cone-t2-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(T2Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 fact895 fact900 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic62 _ _ Shared02.fact1178 («conditional_rule.pathless-cone-urysohn» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(T25Space (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 fact895 fact902 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))) :=
  propLogic62 _ _ Shared02.fact1179 («conditional_rule.pathless-cone-functionally-hausdorff» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 fact895 fact904
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(RegularSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact162 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(CompletelyRegularSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact168
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : ¬(NormalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact166 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(CompletelyNormalSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact167
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(PerfectlyNormalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact180
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)) :=
  propLogic25 _ («conditional_rule.pathless-cone-connected» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : PreconnectedSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact169 fact911
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence)) :=
  propLogic3 _ _ Shared02.fact1184 (fun _ ↦ «conditional_rule.pathless-cone-paths» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : ¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic28 _ _ fact17 («conditional_rule.pathless-cone-locally-connected-reflection» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic0 _ _ fact914 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

private theorem fact916 : ¬(Subsingleton (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic1 _ _ fact915 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))) :=
  propLogic2 _ _ _ fact913 fact916 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(TopologyByExample.PathPreconnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 fact895 fact917 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic0 _ _ fact917 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(TopologyByExample.ArcConnectedSpace (sp6)) :=
  propLogic71 _ _ _ _ _ Shared03.fact175 fact895 fact919 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HalfDisc)) (Y := (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(LocallyConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 fact895 fact914
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) :=
  propLogic1 _ _ fact914 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(LocallyPathConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 fact895 fact922
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))) :=
  propLogic0 _ _ fact922 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp6)) :=
  propLogic74 _ _ _ _ _ Shared03.fact175 fact895 fact924
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact184
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(TopologyByExample.BiconnectedSpace (sp6)) :=
  propLogic12 _ _ _ fact899 fact926 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : ¬(TopologyByExample.HasDispersionPoint (sp6)) :=
  propLogic12 _ _ _ fact899 fact926 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp6)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : ¬(TopologyByExample.StronglyConnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact156
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TotallyDisconnectedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact183
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(TotallySeparatedSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact185
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(ZeroDimensionalSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact186
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(TopologyByExample.ScatteredSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact181
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(DiscreteTopology (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact172
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(TopologicalSpace.MetrizableSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact163
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact164
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence)) :=
  propLogic33 _ _ fact859 («conditional_rule.pathless-cone-countably-metacompact» (X :=
    (TopologyByExample.TwoLimitSequence)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : TopologyByExample.CountablyMetacompactSpace (sp6) :=
  propLogic70 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact170 fact937
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(CompactSpace (sp6)) :=
  propLogic114 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact160
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(ParacompactSpace (sp6)) :=
  propLogic73 _ _ _ _ _ Shared03.fact175 fact895 Shared03.fact179
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HalfDisc)) (Y :=
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : T0Space (sp29) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact839 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : T1Space (sp29) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact799 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : T2Space (sp29) :=
  propLogic72 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact798 Shared03.fact370
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(T25Space (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact484
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(RegularSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact808
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(NormalSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact809
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact810
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact492
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : PreconnectedSpace (sp29) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact820 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(TopologyByExample.PathPreconnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(LocallyConnectedSpace (sp29)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact707
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  propLogic12 _ _ _ fact942 fact957 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic12 _ _ _ fact942 fact957 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic74 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact496
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact497
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact498
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact836
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(DiscreteTopology (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared02.fact823
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact472
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact473
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic70 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact481 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(CompactSpace (sp29)) :=
  propLogic114 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : ¬(ParacompactSpace (sp29)) :=
  propLogic73 _ _ _ _ _ Shared01.fact485 Shared03.fact373 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.WarsawCircle)))

private theorem fact971 : TopologyByExample.HasClosedPoint (sp30) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (TopologyByExample.LongLine)) (Y
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(T0Space (sp4)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(T1Space (sp4)) :=
  propLogic1 _ _ fact972 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : TopologyByExample.PathPreconnectedSpace (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact438 Shared03.fact397
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic81 _ _ _ fact971 fact974 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TopologyByExample.ArcConnectedSpace (sp4)) :=
  propLogic24 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(T2Space (sp4)) :=
  propLogic10 _ _ _ fact975 fact976 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(T25Space (sp4)) :=
  propLogic1 _ _ fact977 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic0 _ _ fact978 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : RegularSpace (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact921 Shared03.fact377
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : RegularSpace (sp4) :=
  propLogic81 _ _ _ fact971 fact980 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : CompletelyRegularSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact922 Shared03.fact380
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : CompletelyRegularSpace (sp4) :=
  propLogic61 _ _ _ fact971 fact982 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : NormalSpace (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact469 Shared03.fact392
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : NormalSpace (sp4) :=
  propLogic81 _ _ _ fact971 fact984 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : CompletelyNormalSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact430 Shared03.fact375
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : CompletelyNormalSpace (sp4) :=
  propLogic61 _ _ _ fact971 fact986 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic84 _ _ _ fact971 fact988 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : PreconnectedSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact439 Shared03.fact383
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : PreconnectedSpace (sp4) :=
  propLogic61 _ _ _ fact971 fact990 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(LocallyConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(LocallyConnectedSpace (sp4)) :=
  propLogic84 _ _ _ fact971 fact992 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(LocallyPathConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(LocallyPathConnectedSpace (sp4)) :=
  propLogic84 _ _ _ fact971 fact994
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic24 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact997 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic0 _ _ fact1000 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic1 _ _ fact977 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic0 _ _ fact972 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(DiscreteTopology (sp4)) :=
  propLogic0 _ _ fact993 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic0 _ _ fact989 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic0 _ _ fact1006 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact449 Shared03.fact387
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : TopologyByExample.CountablyMetacompactSpace (sp4) :=
  propLogic61 _ _ _ fact971 fact1008
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(CompactSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(CompactSpace (sp4)) :=
  propLogic120 _ _ _ fact971 fact1010 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(ParacompactSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(ParacompactSpace (sp4)) :=
  propLogic84 _ _ _ fact971 fact1012 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : T1Space TopologyByExample.UltrafilterCap.fanPoint := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : T0Space TopologyByExample.UltrafilterCap.fanPoint :=
  propLogic3 _ _ fact1014 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : T0Space (sp44) :=
  propLogic105 _ _ fact1015 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : T1Space (sp44) :=
  propLogic105 _ _ fact1014 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(T2Space TopologyByExample.UltrafilterCap.fanPoint) :=
    TopologyByExample.UltrafilterCap.not_t2

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : ¬(T2Space (sp44)) :=
  propLogic32 _ _ fact1018 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(T25Space TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic1 _ _ fact1018 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(T25Space (sp44)) :=
  propLogic107 _ _ fact1020 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1020 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic107 _ _ fact1022 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(RegularSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic12 _ _ _ fact1015 fact1020 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(RegularSpace (sp44)) :=
  propLogic32 _ _ fact1024 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(CompletelyRegularSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1024 (fun _ ↦ «conditional_rule.completely-regular-implies-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic107 _ _ fact1026 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

private theorem fact1028 : R0Space TopologyByExample.UltrafilterCap.fanPoint :=
  propLogic3 _ _ fact1014 (fun _ ↦ «conditional_rule.t1-implies-r0» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(NormalSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic39 _ _ _ fact1028 fact1026 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(NormalSpace (sp44)) :=
  propLogic32 _ _ fact1029 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(CompletelyNormalSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1029 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic32 _ _ fact1031 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : ¬(PerfectlyNormalSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic1 _ _ fact1031 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic13 _ _ fact1033 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : PreconnectedSpace (sp44) :=
  propLogic3 _ _ fact1035 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint := inferInstance

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
    TopologyByExample.UltrafilterCap.not_stronglyConnected_fan

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(LocallyConnectedSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic11 _ _ _ fact1038 fact1039 (fun _ _ ↦
    «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(LocallyConnectedSpace (sp44)) :=
  propLogic32 _ _ fact1040 («conditional_rule.uniform-cone-locally-connected-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(LocallyPathConnectedSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic1 _ _ fact1040 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(LocallyPathConnectedSpace (sp44)) :=
  propLogic32 _ _ fact1042 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic0 _ _ fact1043 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition1045 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := by
  have h1999 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := inferInstance
  exact h1999

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  have _h2000 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1046 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  have _h2005 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : ¬(Subsingleton (sp44)) :=
  propLogic1 _ _ fact1046 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic48 _ _ _ fact1035 fact1049 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1018 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic32 _ _ fact1051 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(DiscreteTopology (sp44)) :=
  propLogic0 _ _ fact1052 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic9 _ _ _ fact1036 fact1053 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic1 _ _ fact1019 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(ZeroDimensionalSpace (sp44)) :=
  have _h2022 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  have _h2025 : Nonempty TopologyByExample.UltrafilterCap.fanPoint := condition1045
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1051 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic32 _ _ fact1058 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCap.fanPoint :=
    TopologyByExample.UltrafilterCap.countablyMetacompact_fan

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic105 _ _ fact1060 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(ParacompactSpace TopologyByExample.UltrafilterCap.fanPoint) :=
    CompactParacompactProfiles.ultrafilterAttachmentPuncturedFanPoint_not_paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(CompactSpace TopologyByExample.UltrafilterCap.fanPoint) :=
  propLogic0 _ _ fact1062 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(CompactSpace (sp44)) :=
  propLogic32 _ _ fact1063 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(ParacompactSpace (sp44)) :=
  propLogic13 _ _ fact1062 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.UltrafilterCap.fanPoint)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : T0Space (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared00.fact133 Shared01.fact728
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : ¬(T1Space (sp58)) :=
  have _h2043 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-t1» (X := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(T1Space (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1067 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(T2Space (sp58)) :=
  have _h2048 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-t2» (X := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(T2Space (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1069 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(T25Space (sp58)) :=
  have _h2053 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-urysohn» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1072 : ¬(T25Space (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1071
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1073 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  have _h2058 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-functionally-hausdorff» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1074 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp7)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1073
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1075 : ¬(RegularSpace (sp58)) :=
  have _h2063 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-regular» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1076 : ¬(RegularSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1075
    («conditional_rule.wedge-regular» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1077 : ¬(CompletelyRegularSpace (sp58)) :=
  have _h2068 : Nonempty TopologyByExample.WarsawCircle := condition874
  propLogic22 _ («conditional_rule.open-extension-not-completely-regular» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1078 : ¬(CompletelyRegularSpace (sp7)) :=
  propLogic71 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1077
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1079 : NormalSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact469 Shared01.fact723
    («conditional_rule.wedge-normal» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1080 : CompletelyNormalSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact430 Shared01.fact713
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1081 : ¬(PerfectlyNormalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared02.fact905
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1082 : PreconnectedSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact439 Shared01.fact714
    («conditional_rule.wedge-connected» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1083 : TopologyByExample.PathPreconnectedSpace (sp7) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact438 Shared01.fact724
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1084 : TopologyByExample.ArcConnectedSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact1220 Shared01.fact708
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1085 : ¬(LocallyConnectedSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared01.fact722
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1086 : ¬(LocallyPathConnectedSpace (sp58)) :=
  propLogic23 _ _ Shared02.fact896 («conditional_rule.open-extension-locally-path-connected» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1087 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1086
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1088 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic63 _ _ _ Shared00.fact1056 («conditional_rule.open-extension-locally-arc-connected» (X
    := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1089 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared01.fact715 fact1088
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

private theorem condition1090 : Nontrivial TopologyByExample.LongLine := by
  have h2094 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h2094

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1091 : ¬(TopologyByExample.BiconnectedSpace (sp7)) :=
  have _h2095 : Nontrivial TopologyByExample.LongLine := condition1090
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact439 Shared01.fact714
    Shared01.fact721 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1092 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic1 _ _ fact1091 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1093 : ¬(TopologyByExample.StronglyConnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1094 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1095 : ¬(TotallyDisconnectedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1096 : ¬(TotallySeparatedSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1097 : ¬(ZeroDimensionalSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1098 : ¬(TopologyByExample.ScatteredSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1099 : ¬(DiscreteTopology (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1100 : ¬(TopologicalSpace.MetrizableSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1101 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

private theorem fact1102 : TopologyByExample.CountablyParacompactSpace (sp58) :=
  propLogic25 _ («conditional_rule.open-extension-countably-paracompact» (X :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1103 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic3 _ _ fact1102 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1104 : TopologyByExample.CountablyMetacompactSpace (sp7) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact449 fact1103
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.LongLine)) (Y :=
    (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1105 : ¬(CompactSpace (sp7)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1106 : ¬(ParacompactSpace (sp7)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared01.fact715 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.LongLine)) (Y := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1107 : ¬(T0Space (sp3)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1108 : ¬(T1Space (sp3)) :=
  propLogic1 _ _ fact1107 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1109 : ¬(T2Space (sp3)) :=
  propLogic1 _ _ fact1108 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1110 : ¬(T25Space (sp3)) :=
  propLogic1 _ _ fact1109 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1111 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic0 _ _ fact1110 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1112 : RegularSpace (sp3) :=
  propLogic81 _ _ _ fact971 fact980 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1113 : CompletelyRegularSpace (sp3) :=
  propLogic61 _ _ _ fact971 fact982 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1114 : NormalSpace (sp3) :=
  propLogic81 _ _ _ fact971 fact984 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1115 : CompletelyNormalSpace (sp3) :=
  propLogic61 _ _ _ fact971 fact986 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1116 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic84 _ _ _ fact971 fact988 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1117 : PreconnectedSpace (sp3) :=
  propLogic61 _ _ _ fact971 fact990 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1118 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic81 _ _ _ fact971 fact974 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1119 : TopologyByExample.ArcConnectedSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact1220 Shared03.fact396
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1120 : TopologyByExample.ArcConnectedSpace (sp3) :=
  propLogic61 _ _ _ fact971 fact1119 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1121 : ¬(LocallyConnectedSpace (sp3)) :=
  propLogic84 _ _ _ fact971 fact992 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1122 : ¬(LocallyPathConnectedSpace (sp3)) :=
  propLogic84 _ _ _ fact971 fact994
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1123 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1124 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  propLogic24 _ _ fact971 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1125 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact1124 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1126 : ¬(TopologyByExample.StronglyConnectedSpace (sp3)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1127 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1128 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic0 _ _ fact1127 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1129 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic1 _ _ fact1128 (fun _ ↦
    «conditional_rule.totally-separated-implies-totally-disconnected» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1130 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic47 _ _ fact971 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1131 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic0 _ _ fact1107 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1132 : ¬(DiscreteTopology (sp3)) :=
  propLogic0 _ _ fact1121 (fun _ ↦ «conditional_rule.discrete-implies-locally-connected» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1133 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic0 _ _ fact1116 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1134 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic0 _ _ fact1133 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp3)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1135 : TopologyByExample.CountablyMetacompactSpace (sp3) :=
  propLogic61 _ _ _ fact971 fact1008
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1136 : ¬(CompactSpace (sp3)) :=
  propLogic120 _ _ _ fact971 fact1010 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1137 : ¬(ParacompactSpace (sp3)) :=
  propLogic84 _ _ _ fact971 fact1012 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1138 : T0Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact133 Shared01.fact727
    («conditional_rule.wedge-t0» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1139 : T1Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact411 Shared03.fact371
    («conditional_rule.wedge-t1» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1140 : T2Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact410 Shared03.fact370
    («conditional_rule.wedge-t2» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1141 : T25Space (sp30) :=
  propLogic72 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact682 Shared00.fact1066
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1142 : TopologyByExample.FunctionallyHausdorffSpace (sp30) :=
  propLogic70 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact673 Shared00.fact1052
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1143 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic74 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1144 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  have _h2202 : Nontrivial TopologyByExample.LongLine := condition1090
  propLogic69 _ _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared03.fact439 Shared03.fact383
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.LongLine)) (Y := (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1145 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic1 _ _ fact1144 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1146 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1147 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact908
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1148 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact678
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1149 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact680
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1150 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact968
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1151 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact130
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1152 : ¬(DiscreteTopology (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact907
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1153 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic73 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared02.fact906
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1154 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic114 _ _ _ _ _ Shared03.fact413 Shared03.fact373 Shared00.fact671
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.LongLine)) (Y :=
    (TopologyByExample.WarsawCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1155 : T1Space TopologyByExample.Telophase :=
    TopologyByExample.Telophase.t1Space

private theorem condition1156 : Nonempty TopologyByExample.Telophase := by
  have h2226 : Nonempty TopologyByExample.Telophase := inferInstance
  exact h2226

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1157 : TopologyByExample.HasClosedPoint TopologyByExample.Telophase :=
  have _h2227 : Nonempty TopologyByExample.Telophase := condition1156
  propLogic3 _ _ fact1155 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1158 : T0Space TopologyByExample.Telophase :=
  propLogic3 _ _ fact1155 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1159 : T0Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact291 fact1158
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1160 : T1Space (sp19) :=
  propLogic72 _ _ _ _ _ Shared03.fact273 fact1157 Shared03.fact271 fact1155
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.Telophase)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15
