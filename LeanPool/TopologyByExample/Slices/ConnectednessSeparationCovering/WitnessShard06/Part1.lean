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
public import LeanPool.TopologyByExample.Spaces.CofiniteWithDiscreteTail
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteLoop
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteTail
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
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
import LeanPool.TopologyByExample.Theorems.DispersionExamples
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

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.MixedRay) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteTail)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittStarIndiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittStarIndiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.HewittTPDRudinBernstein.Space))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittStarIndiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTPDRudinBernstein.Space) (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.HewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.RadialPlane) (TopologyByExample.HewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.ClosedExtension (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := (TopologyByExample.HewittTPDRudinBernstein.Space) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.KirchSpace) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittStarDoubledCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (TopologyByExample.KnasterKuratowskiFan)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.HewittStarIndiscreteLoop) ⊕
    (TopologyByExample.HewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittStarIndiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := (TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := TopologyByExample.UniformCone
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.HewittTPDRudinBernstein.Space) ×
    (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := (TopologyByExample.HewittTelophase) ⊕
    (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := (WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (CofiniteTopology ℕ) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := TopologyByExample.UniformCone
    (TopologyByExample.InterlockingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := (TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (unitInterval) ⊕
    (TopologyByExample.HewittTPDRudinBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (TopologyByExample.IntegerBroom) ×
    (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := TopologyByExample.UniformCone
    (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (TopologyByExample.RadialPlane) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := TopologyByExample.OpenExtension (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp76 := TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp77 := (WithTopology (ℝ) ⊤) ⊕ (TopologyByExample.LongLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp78 := TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp79 := (WithTopology Bool ⊤) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp80 := (WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared01.fact727 Shared03.fact314
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T1Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact371 Shared03.fact313
    («conditional_rule.wedge-t1» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : T2Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact370 Shared03.fact329
    («conditional_rule.wedge-t2» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : T25Space (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared00.fact1066 Shared03.fact328
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact315
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : RegularSpace (sp22) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact377 Shared03.fact325
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact316
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact311
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact312
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact322
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact10 : PreconnectedSpace (sp22) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact383 Shared03.fact307
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact11 : ¬(TopologyByExample.PathPreconnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(TopologyByExample.ArcConnectedSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact308
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact321
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

private theorem condition16 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := by
  have h34 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := inferInstance
  exact h34

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h35 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := condition16
  propLogic110 _ _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact383 Shared03.fact307
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact17 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.StronglyConnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared01.fact707
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact326
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact330
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact331
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact327
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(DiscreteTopology (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact317
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact323
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact309
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologyByExample.CountablyMetacompactSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(CompactSpace (sp22)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(ParacompactSpace (sp22)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared03.fact319 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(T0Space (sp59)) :=
  propLogic68 _ _ _ Shared03.fact598 («conditional_rule.sum-t0» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : ¬(T1Space (sp59)) :=
  propLogic68 _ _ _ Shared03.fact653 («conditional_rule.sum-t1» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : ¬(T2Space (sp59)) :=
  propLogic68 _ _ _ Shared03.fact636 («conditional_rule.sum-t2» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(T25Space (sp59)) :=
  propLogic68 _ _ _ Shared03.fact663 («conditional_rule.sum-urysohn» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact315 («conditional_rule.sum-functionally-hausdorff» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : RegularSpace (sp59) :=
  propLogic137 _ _ _ Shared03.fact704 Shared03.fact325 («conditional_rule.sum-regular» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(CompletelyRegularSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact316 («conditional_rule.sum-completely-regular» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(NormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact311 («conditional_rule.sum-normal» (X := (WithTopology Bool ⊤)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(CompletelyNormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact312 («conditional_rule.sum-completely-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(PerfectlyNormalSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact322 («conditional_rule.sum-perfectly-normal» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition41 : Nonempty (WithTopology Bool ⊤) := by
  have h85 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h85
  have h84 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h85
    exact (inferInstance))
  exact h84

private theorem condition42 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := by
  have h87 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := inferInstance
  exact h87

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(PreconnectedSpace (sp59)) :=
  have _h86 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h88 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TopologyByExample.PathPreconnectedSpace (sp59)) :=
  have _h91 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h92 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : ¬(TopologyByExample.ArcConnectedSpace (sp59)) :=
  propLogic0 _ _ fact44 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : LocallyConnectedSpace (sp59) :=
  propLogic137 _ _ _ Shared03.fact631 Shared03.fact305 («conditional_rule.sum-locally-connected» (X
    := (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(LocallyPathConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact308 («conditional_rule.sum-locally-path-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact321 («conditional_rule.sum-locally-arc-connected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologyByExample.BiconnectedSpace (sp59)) :=
  propLogic0 _ _ fact43 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologyByExample.HasDispersionPoint (sp59)) :=
  propLogic8 _ _ _ fact46 fact44 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp59)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.StronglyConnectedSpace (sp59)) :=
  have _h107 : Nonempty (WithTopology Bool ⊤) := condition41
  have _h108 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (WithTopology Bool ⊤)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp59)) :=
  propLogic68 _ _ _ Shared03.fact659 («conditional_rule.sum-totally-path-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TotallyDisconnectedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact326 («conditional_rule.sum-totally-disconnected» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(TotallySeparatedSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact330 («conditional_rule.sum-totally-separated» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(ZeroDimensionalSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact331 («conditional_rule.sum-zero-dimensional» (X := (WithTopology
    Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(TopologyByExample.ScatteredSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact327 («conditional_rule.sum-scattered» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(DiscreteTopology (sp59)) :=
  propLogic93 _ _ _ Shared03.fact317 («conditional_rule.sum-discrete» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologicalSpace.MetrizableSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact323 («conditional_rule.sum-metrizable» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact309 («conditional_rule.sum-completely-metrizable» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(TopologyByExample.CountablyMetacompactSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact301 («conditional_rule.sum-countably-metacompact» (X :=
    (WithTopology Bool ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(CompactSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact304 («conditional_rule.sum-compact» (X := (WithTopology Bool ⊤))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : ¬(ParacompactSpace (sp59)) :=
  propLogic93 _ _ _ Shared03.fact324 («conditional_rule.sum-paracompact» (X := (WithTopology Bool
    ⊤)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : T0Space (sp66) :=
  propLogic137 _ _ _ Shared01.fact1119 Shared03.fact314 («conditional_rule.sum-t0» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : T1Space (sp66) :=
  propLogic137 _ _ _ Shared01.fact1105 Shared03.fact313 («conditional_rule.sum-t1» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : T2Space (sp66) :=
  propLogic137 _ _ _ Shared01.fact1104 Shared03.fact329 («conditional_rule.sum-t2» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : T25Space (sp66) :=
  propLogic137 _ _ _ Shared01.fact1123 Shared03.fact328 («conditional_rule.sum-urysohn» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact315 («conditional_rule.sum-functionally-hausdorff» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : RegularSpace (sp66) :=
  propLogic137 _ _ _ Shared01.fact1091 Shared03.fact325 («conditional_rule.sum-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(CompletelyRegularSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact316 («conditional_rule.sum-completely-regular» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(NormalSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact311 («conditional_rule.sum-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(CompletelyNormalSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact312 («conditional_rule.sum-completely-normal» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(PerfectlyNormalSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact322 («conditional_rule.sum-perfectly-normal» (X := (unitInterval))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition73 : Nonempty unitInterval := by
  have h153 : Nonempty unitInterval := inferInstance
  exact h153

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(PreconnectedSpace (sp66)) :=
  have _h154 : Nonempty unitInterval := condition73
  have _h155 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(TopologyByExample.PathPreconnectedSpace (sp66)) :=
  have _h158 : Nonempty unitInterval := condition73
  have _h159 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(TopologyByExample.ArcConnectedSpace (sp66)) :=
  propLogic0 _ _ fact75 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : LocallyConnectedSpace (sp66) :=
  propLogic137 _ _ _ Shared01.fact1109 Shared03.fact305 («conditional_rule.sum-locally-connected»
    (X := (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : ¬(LocallyPathConnectedSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact308 («conditional_rule.sum-locally-path-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact321 («conditional_rule.sum-locally-arc-connected» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.BiconnectedSpace (sp66)) :=
  propLogic0 _ _ fact74 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp66)) :=
  propLogic68 _ _ _ Shared01.fact1121 («conditional_rule.sum-totally-path-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.HasDispersionPoint (sp66)) :=
  propLogic12 _ _ _ fact64 fact81 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp66)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.StronglyConnectedSpace (sp66)) :=
  have _h176 : Nonempty unitInterval := condition73
  have _h177 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TotallyDisconnectedSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact326 («conditional_rule.sum-totally-disconnected» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TotallySeparatedSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact330 («conditional_rule.sum-totally-separated» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(ZeroDimensionalSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact331 («conditional_rule.sum-zero-dimensional» (X := (unitInterval))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TopologyByExample.ScatteredSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact327 («conditional_rule.sum-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(DiscreteTopology (sp66)) :=
  propLogic93 _ _ _ Shared03.fact317 («conditional_rule.sum-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TopologicalSpace.MetrizableSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact323 («conditional_rule.sum-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact309 («conditional_rule.sum-completely-metrizable» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologyByExample.CountablyMetacompactSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact301 («conditional_rule.sum-countably-metacompact» (X :=
    (unitInterval)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(CompactSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact304 («conditional_rule.sum-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(ParacompactSpace (sp66)) :=
  propLogic93 _ _ _ Shared03.fact324 («conditional_rule.sum-paracompact» (X := (unitInterval)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : ¬(T0Space (sp47)) :=
  propLogic47 _ _ Shared03.fact319 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : ¬(T1Space (sp47)) :=
  propLogic1 _ _ fact94 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(T2Space (sp47)) :=
  propLogic1 _ _ fact95 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(T25Space (sp47)) :=
  propLogic1 _ _ fact96 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic0 _ _ fact97 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : RegularSpace (sp47) :=
  propLogic81 _ _ _ Shared03.fact319 Shared03.fact325
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic120 _ _ _ Shared03.fact319 Shared03.fact316
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(NormalSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact319 Shared03.fact311
    («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic120 _ _ _ Shared03.fact319 Shared03.fact312
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact319 Shared03.fact322
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : PreconnectedSpace (sp47) :=
  propLogic61 _ _ _ Shared03.fact319 Shared03.fact307
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact319 Shared03.fact299
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic120 _ _ _ Shared03.fact319 Shared03.fact300
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : LocallyConnectedSpace (sp47) :=
  propLogic81 _ _ _ Shared03.fact319 Shared03.fact305
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact319 Shared03.fact308
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact319
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic24 _ _ Shared03.fact319 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact110 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact319
    («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact319
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact113 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact114 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ Shared03.fact319 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ fact94 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(WeaklyLocallyCompactSpace
    TopologyByExample.HewittTPDRudinBernstein.Space) :=
  propLogic27 _ _ _ Shared03.fact325 Shared03.fact316 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(WeaklyLocallyCompactSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact319 fact118
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact119 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact103 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic8 _ _ _ fact107 fact108 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(TopologyByExample.CountablyMetacompactSpace (sp47)) :=
  propLogic120 _ _ _ Shared03.fact319 Shared03.fact301
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : ¬(CompactSpace (sp47)) :=
  propLogic120 _ _ _ Shared03.fact319 Shared03.fact304
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : ¬(ParacompactSpace (sp47)) :=
  propLogic84 _ _ _ Shared03.fact319 Shared03.fact324
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : T0Space (sp41) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1119 Shared03.fact314
    («conditional_rule.wedge-t0» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : T1Space (sp41) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1105 Shared03.fact313
    («conditional_rule.wedge-t1» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : T2Space (sp41) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1104 Shared03.fact329
    («conditional_rule.wedge-t2» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : T25Space (sp41) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1123 Shared03.fact328
    («conditional_rule.wedge-urysohn» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact315
    («conditional_rule.wedge-functionally-hausdorff» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : RegularSpace (sp41) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1091 Shared03.fact325
    («conditional_rule.wedge-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(CompletelyRegularSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact316
    («conditional_rule.wedge-completely-regular» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(NormalSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact311
    («conditional_rule.wedge-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(CompletelyNormalSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact312
    («conditional_rule.wedge-completely-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(PerfectlyNormalSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact322
    («conditional_rule.wedge-perfectly-normal» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : PreconnectedSpace (sp41) :=
  propLogic109 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1094 Shared03.fact307
    («conditional_rule.wedge-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact137 : ¬(TopologyByExample.PathPreconnectedSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : ¬(TopologyByExample.ArcConnectedSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact139 : LocallyConnectedSpace (sp41) :=
  propLogic113 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1109 Shared03.fact305
    («conditional_rule.wedge-locally-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : ¬(LocallyPathConnectedSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact308
    («conditional_rule.wedge-locally-path-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact321
    («conditional_rule.wedge-locally-arc-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact142 : ¬(TopologyByExample.BiconnectedSpace (sp41)) :=
  have _h296 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := condition16
  propLogic110 _ _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1094 Shared03.fact307
    Shared01.fact1108 («conditional_rule.wedge-not-biconnected-left» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(TopologyByExample.HasDispersionPoint (sp41)) :=
  propLogic1 _ _ fact142 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp41)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact144 : ¬(TopologyByExample.StronglyConnectedSpace (sp41)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1118
    («conditional_rule.wedge-strongly-connected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp41)) :=
  propLogic149 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared01.fact1121
    («conditional_rule.wedge-totally-path-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact146 : ¬(TotallyDisconnectedSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact326
    («conditional_rule.wedge-totally-disconnected» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TotallySeparatedSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact330
    («conditional_rule.wedge-totally-separated» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact148 : ¬(ZeroDimensionalSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact331
    («conditional_rule.wedge-zero-dimensional» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact149 : ¬(TopologyByExample.ScatteredSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact327
    («conditional_rule.wedge-scattered» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact150 : ¬(DiscreteTopology (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact317
    («conditional_rule.wedge-discrete» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact151 : ¬(TopologicalSpace.MetrizableSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact323
    («conditional_rule.wedge-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact309
    («conditional_rule.wedge-completely-metrizable» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.CountablyMetacompactSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact154 : ¬(CompactSpace (sp41)) :=
  propLogic173 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : ¬(ParacompactSpace (sp41)) :=
  propLogic112 _ _ _ _ _ Shared01.fact1107 Shared03.fact319 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (unitInterval)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : TopologyByExample.HasClosedPoint (sp7) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : TopologyByExample.HasClosedPoint (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-has-closed-point» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(T0Space (sp75)) :=
  propLogic23 _ _ Shared03.fact598 («conditional_rule.open-extension-t0» (X := (WithTopology Bool
    ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(T0Space (sp7)) :=
  propLogic186 _ _ _ _ _ fact157 Shared02.fact121 fact158 («conditional_rule.wedge-t0» (X :=
    (sp75)) (Y := (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(T0Space (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact156 fact159 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(T1Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact560 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(T2Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact561 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(T25Space (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact572
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact164 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact573
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(RegularSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact567
    («conditional_rule.wedge-regular» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact568
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : NormalSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-normal» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : NormalSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact157 Shared02.fact121 fact167 Shared02.fact109
    («conditional_rule.wedge-normal» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : NormalSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact578 fact168
    («conditional_rule.wedge-normal» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : CompletelyNormalSpace (sp75) :=
  propLogic26 _ _ Shared03.fact676 («conditional_rule.open-extension-completely-normal» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : CompletelyNormalSpace (sp7) :=
  propLogic185 _ _ _ _ _ fact157 Shared02.fact121 fact170 Shared02.fact106
    («conditional_rule.wedge-completely-normal» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : CompletelyNormalSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact564 fact171
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact580
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : PreconnectedSpace (sp75) :=
  propLogic25 _ («conditional_rule.open-extension-connected» (X := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : PreconnectedSpace (sp7) :=
  propLogic185 _ _ _ _ _ fact157 Shared02.fact121 fact174 Shared02.fact113
    («conditional_rule.wedge-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : PreconnectedSpace (sp2) :=
  propLogic109 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact570 fact175
    («conditional_rule.wedge-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(TopologyByExample.PathPreconnectedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact98
    («conditional_rule.wedge-path-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : ¬(TopologyByExample.PathPreconnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact156 fact177 («conditional_rule.wedge-path-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : ¬(TopologyByExample.ArcConnectedSpace (sp7)) :=
  propLogic192 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact99
    («conditional_rule.wedge-arc-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : ¬(TopologyByExample.ArcConnectedSpace (sp2)) :=
  propLogic173 _ _ _ _ _ Shared03.fact574 fact156 fact179 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : LocallyConnectedSpace (sp75) :=
  propLogic26 _ _ Shared03.fact631 («conditional_rule.open-extension-locally-connected» (X :=
    (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : LocallyConnectedSpace (sp7) :=
  propLogic184 _ _ _ _ _ fact157 Shared02.fact121 fact181 Shared02.fact123
    («conditional_rule.wedge-locally-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : LocallyConnectedSpace (sp2) :=
  propLogic113 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact577 fact182
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact184 : ¬(LocallyPathConnectedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact127
    («conditional_rule.wedge-locally-path-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(LocallyPathConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact156 fact184
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp7)) :=
  propLogic191 _ _ _ _ _ fact157 Shared02.fact121 Shared02.fact128
    («conditional_rule.wedge-locally-arc-connected» (X := (sp75)) (Y :=
    (TopologyByExample.BernsteinPlane.carrier)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic112 _ _ _ _ _ Shared03.fact574 fact156 fact186
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologyByExample.HasDispersionPoint (sp7)) :=
  propLogic8 _ _ _ fact182 fact177 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp7)))

private theorem condition189 : Nontrivial TopologyByExample.MixedRay := by
  have h391 : Nontrivial TopologyByExample.MixedRay := inferInstance
  exact h391

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  have _h392 : Nontrivial TopologyByExample.MixedRay := condition189
  propLogic110 _ _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact570 fact175 fact188
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact190 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(TopologyByExample.StronglyConnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact583
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact585
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact584
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact586
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact587
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact581
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(DiscreteTopology (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact571
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact562
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact563
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact556
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.MixedRay)) (Y :=
    (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(CompactSpace (sp2)) :=
  propLogic111 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact559
    («conditional_rule.wedge-compact» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(ParacompactSpace (sp2)) :=
  propLogic149 _ _ _ _ _ Shared03.fact574 fact156 Shared03.fact579
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.MixedRay)) (Y := (sp7)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : TopologyByExample.HasClosedPoint (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(T0Space (sp19)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(T1Space (sp19)) :=
  propLogic1 _ _ fact205 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : TopologyByExample.PathPreconnectedSpace (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic45 _ _ _ fact204 fact207 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : ¬(TopologyByExample.ArcConnectedSpace (sp19)) :=
  propLogic24 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(T2Space (sp19)) :=
  propLogic10 _ _ _ fact208 fact209 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(T25Space (sp19)) :=
  propLogic1 _ _ fact210 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic0 _ _ fact211 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : RegularSpace (sp55) :=
  propLogic4 _ _ Shared03.fact325 (fun _ ↦ «conditional_rule.uniform-cone-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : RegularSpace (sp19) :=
  propLogic45 _ _ _ fact204 fact213 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic107 _ _ Shared03.fact316 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic44 _ _ _ fact204 fact215 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : ¬(NormalSpace (sp55)) :=
  propLogic32 _ _ Shared03.fact311 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(NormalSpace (sp19)) :=
  propLogic46 _ _ _ fact204 fact217 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic32 _ _ Shared03.fact312 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic44 _ _ _ fact204 fact219 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic13 _ _ Shared03.fact322 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic46 _ _ _ fact204 fact221 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : PreconnectedSpace (sp55) :=
  propLogic3 _ _ fact207 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : PreconnectedSpace (sp19) :=
  propLogic43 _ _ _ fact204 fact223 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : LocallyConnectedSpace (sp55) :=
  propLogic4 _ _ Shared03.fact305 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : LocallyConnectedSpace (sp19) :=
  propLogic45 _ _ _ fact204 fact225 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic32 _ _ Shared03.fact308
    («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic46 _ _ _ fact204 fact227
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  propLogic24 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact230 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : ¬(TopologyByExample.StronglyConnectedSpace (sp19)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic0 _ _ fact233 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic1 _ _ fact210 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic0 _ _ fact205 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp19)))

private theorem fact238 : ¬(WeaklyLocallyCompactSpace (sp55)) :=
  propLogic107 _ _ Shared03.fact304 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

private theorem fact239 : ¬(WeaklyLocallyCompactSpace (sp19)) :=
  propLogic46 _ _ _ fact204 fact238
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(DiscreteTopology (sp19)) :=
  propLogic0 _ _ fact239 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic0 _ _ fact222 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact242 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic8 _ _ _ fact226 fact228 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : ¬(TopologyByExample.CountablyMetacompactSpace (sp55)) :=
  propLogic107 _ _ Shared03.fact301 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact244 : ¬(TopologyByExample.CountablyMetacompactSpace (sp19)) :=
  propLogic44 _ _ _ fact204 fact243
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : ¬(CompactSpace (sp55)) :=
  propLogic32 _ _ Shared03.fact304 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(CompactSpace (sp19)) :=
  propLogic44 _ _ _ fact204 fact245 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact247 : ¬(ParacompactSpace (sp55)) :=
  propLogic13 _ _ Shared03.fact324 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : ¬(ParacompactSpace (sp19)) :=
  propLogic46 _ _ _ fact204 fact247 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact249 : ¬(T0Space (sp18)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(T1Space (sp18)) :=
  propLogic1 _ _ fact249 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact251 : ¬(T2Space (sp18)) :=
  propLogic1 _ _ fact250 (fun _ ↦ «conditional_rule.t2-implies-t1» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(T25Space (sp18)) :=
  propLogic1 _ _ fact251 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact253 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp18)) :=
  propLogic0 _ _ fact252 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact254 : RegularSpace (sp18) :=
  propLogic45 _ _ _ fact204 fact213 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(CompletelyRegularSpace (sp18)) :=
  propLogic44 _ _ _ fact204 fact215 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(NormalSpace (sp18)) :=
  propLogic46 _ _ _ fact204 fact217 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact257 : ¬(CompletelyNormalSpace (sp18)) :=
  propLogic44 _ _ _ fact204 fact219 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : ¬(PerfectlyNormalSpace (sp18)) :=
  propLogic46 _ _ _ fact204 fact221 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : PreconnectedSpace (sp18) :=
  propLogic43 _ _ _ fact204 fact223 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : TopologyByExample.PathPreconnectedSpace (sp18) :=
  propLogic45 _ _ _ fact204 fact207 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : TopologyByExample.ArcConnectedSpace (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : TopologyByExample.ArcConnectedSpace (sp18) :=
  propLogic43 _ _ _ fact204 fact261 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : LocallyConnectedSpace (sp18) :=
  propLogic45 _ _ _ fact204 fact225 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(LocallyPathConnectedSpace (sp18)) :=
  propLogic46 _ _ _ fact204 fact227
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp18)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologyByExample.BiconnectedSpace (sp18)) :=
  propLogic24 _ _ fact204 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact267 : ¬(TopologyByExample.HasDispersionPoint (sp18)) :=
  propLogic1 _ _ fact266 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.StronglyConnectedSpace (sp18)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp18)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(TotallyDisconnectedSpace (sp18)) :=
  propLogic0 _ _ fact269 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : ¬(TotallySeparatedSpace (sp18)) :=
  propLogic1 _ _ fact270 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : ¬(ZeroDimensionalSpace (sp18)) :=
  propLogic47 _ _ fact204 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(TopologyByExample.ScatteredSpace (sp18)) :=
  propLogic0 _ _ fact249 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp18)))

private theorem fact274 : ¬(WeaklyLocallyCompactSpace (sp18)) :=
  propLogic46 _ _ _ fact204 fact238
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(DiscreteTopology (sp18)) :=
  propLogic0 _ _ fact274 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(TopologicalSpace.MetrizableSpace (sp18)) :=
  propLogic0 _ _ fact258 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp18)) :=
  propLogic8 _ _ _ fact263 fact264 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp18)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(TopologyByExample.CountablyMetacompactSpace (sp18)) :=
  propLogic44 _ _ _ fact204 fact243
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(CompactSpace (sp18)) :=
  propLogic44 _ _ _ fact204 fact245 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(ParacompactSpace (sp18)) :=
  propLogic46 _ _ _ fact204 fact247 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : T0Space (sp55) :=
  propLogic105 _ _ Shared03.fact314 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : T1Space (sp55) :=
  propLogic105 _ _ Shared03.fact313 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : T2Space (sp55) :=
  propLogic4 _ _ Shared03.fact329 (fun _ ↦ «conditional_rule.uniform-cone-t2» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : T25Space (sp55) :=
  propLogic105 _ _ Shared03.fact328 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic107 _ _ Shared03.fact315 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact227 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact287 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  have _h587 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact287 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h592 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : ¬(Subsingleton (sp55)) :=
  propLogic1 _ _ fact287 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic48 _ _ _ fact207 fact290 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic32 _ _ Shared03.fact323 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(DiscreteTopology (sp55)) :=
  propLogic0 _ _ fact292 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic9 _ _ _ fact223 fact293 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic1 _ _ fact285 (fun _ ↦
    «conditional_rule.totally-separated-implies-functionally-hausdorff» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(ZeroDimensionalSpace (sp55)) :=
  have _h607 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  have _h610 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic32 _ _ Shared03.fact309
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : T0Space (sp4) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact931 Shared03.fact861
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(T1Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact862
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(T2Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact863
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact302 : ¬(T25Space (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact867
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact303 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact849
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : ¬(RegularSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact859
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact305 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact844
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : ¬(NormalSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact909
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact843
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact858
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : PreconnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact912 Shared03.fact845
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact897 Shared03.fact857
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : TopologyByExample.ArcConnectedSpace (sp4) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact896 Shared03.fact840
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : LocallyConnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact926 Shared03.fact852
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : LocallyPathConnectedSpace (sp4) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact925 Shared03.fact853
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact851
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact315 : ¬(TopologyByExample.StronglyConnectedSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic8 _ _ _ fact310 fact315 (fun _ _ ↦
    «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact317 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic8 _ _ _ fact312 fact315 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact865
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact864
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact320 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact866
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact868
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact322 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact860
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : ¬(DiscreteTopology (sp4)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact848
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact324 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact854
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared03.fact842
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact326 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact327 : ¬(CompactSpace (sp4)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(ParacompactSpace (sp4)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared03.fact850 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : T0Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact931 Shared03.fact291
    («conditional_rule.wedge-t0» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact330 : T1Space (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact920 Shared03.fact271
    («conditional_rule.wedge-t1» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : ¬(T2Space (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact267
    («conditional_rule.wedge-t2» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(T25Space (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact283
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact284
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(RegularSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact292
    («conditional_rule.wedge-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(CompletelyRegularSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact279
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(NormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact275
    («conditional_rule.wedge-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(CompletelyNormalSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact276
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(PerfectlyNormalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact290
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : PreconnectedSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact912 Shared03.fact280
    («conditional_rule.wedge-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact340 : TopologyByExample.PathPreconnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact897 Shared03.fact289
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : TopologyByExample.ArcConnectedSpace (sp32) :=
  propLogic109 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact896 Shared03.fact264
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : LocallyConnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact926 Shared03.fact288
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : LocallyPathConnectedSpace (sp32) :=
  propLogic113 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact925 Shared03.fact285
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition345 : Nontrivial TopologyByExample.HewittStarDoubledCircle := by
  have h707 : Nontrivial TopologyByExample.HewittStarDoubledCircle := inferInstance
  exact h707

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(TopologyByExample.BiconnectedSpace (sp32)) :=
  have _h708 : Nontrivial TopologyByExample.HewittStarDoubledCircle := condition345
  propLogic110 _ _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact912 Shared03.fact280
    Shared01.fact923 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.RadialPlane)) (Y := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(TopologyByExample.HasDispersionPoint (sp32)) :=
  propLogic1 _ _ fact346 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp32)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(TopologyByExample.StronglyConnectedSpace (sp32)) :=
  propLogic149 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact286
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.RadialPlane)) (Y
    := (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(TotallyDisconnectedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact293
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(TotallySeparatedSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact295
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(ZeroDimensionalSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact296
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(TopologyByExample.ScatteredSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact294
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : ¬(DiscreteTopology (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact282
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : ¬(TopologicalSpace.MetrizableSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact268
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact356 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact269
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : ¬(TopologyByExample.CountablyMetacompactSpace (sp32)) :=
  propLogic111 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : ¬(CompactSpace (sp32)) :=
  propLogic173 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact266
    («conditional_rule.wedge-compact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : ¬(ParacompactSpace (sp32)) :=
  propLogic112 _ _ _ _ _ Shared01.fact922 Shared03.fact273 Shared03.fact265
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.RadialPlane)) (Y :=
    (TopologyByExample.HewittStarDoubledCircle)))

private theorem condition360 : Nonempty TopologyByExample.RadialPlane := by
  have h737 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h737

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition361 : Nonempty (WithTopology (ℝ) ⊤) := by
  have h740 : Nontrivial (WithTopology (ℝ) ⊤) := inferInstance
  let : Nontrivial (WithTopology (ℝ) ⊤) := h740
  have h739 : Nonempty (WithTopology (ℝ) ⊤) := (by
    let X := WithTopology (ℝ) ⊤
    let h_nontrivial := h740
    exact (inferInstance))
  exact h739

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact362 : ¬(T0Space (sp74)) :=
  have _h738 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h741 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1151 («conditional_rule.product-t0» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(T1Space (sp74)) :=
  have _h744 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h745 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1153 («conditional_rule.product-t1» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(T2Space (sp74)) :=
  have _h748 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h749 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1155 («conditional_rule.product-t2» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : ¬(T25Space (sp74)) :=
  have _h752 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h753 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1157 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp74)) :=
  have _h756 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h757 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact1140 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(RegularSpace (sp74)) :=
  have _h760 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h761 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared01.fact905 («conditional_rule.product-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(CompletelyRegularSpace (sp74)) :=
  have _h764 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h765 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared01.fact911 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(NormalSpace (sp74)) :=
  have _h768 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact909 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(CompletelyNormalSpace (sp74)) :=
  have _h771 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact910 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(PerfectlyNormalSpace (sp74)) :=
  have _h774 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact928 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : PreconnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact912 Shared00.fact439 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.RadialPlane)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : TopologyByExample.PathPreconnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact897 Shared00.fact452 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (TopologyByExample.RadialPlane)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact374 : TopologyByExample.ArcConnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact896 Shared02.fact871 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : LocallyConnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact926 Shared02.fact1143 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (TopologyByExample.RadialPlane)) (Y
    := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact376 : LocallyPathConnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact925 Shared02.fact874 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : TopologyByExample.LocallyArcConnectedSpace (sp74) :=
  propLogic5 _ _ _ Shared01.fact924 Shared02.fact873 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (TopologyByExample.RadialPlane)) (Y :=
    (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : ¬(TopologyByExample.BiconnectedSpace (sp74)) :=
  propLogic167 _ _ _ Shared01.fact930 Shared02.fact876
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(TopologyByExample.HasDispersionPoint (sp74)) :=
  propLogic1 _ _ fact378 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp74)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(TopologyByExample.StronglyConnectedSpace (sp74)) :=
  have _h793 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h794 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared01.fact899 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp74)) :=
  have _h797 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h798 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared02.fact878 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(TotallyDisconnectedSpace (sp74)) :=
  have _h801 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h802 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact458 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TotallySeparatedSpace (sp74)) :=
  have _h805 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h806 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact460 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(ZeroDimensionalSpace (sp74)) :=
  have _h809 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h810 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared01.fact935 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(TopologyByExample.ScatteredSpace (sp74)) :=
  have _h813 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h814 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact455 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact386 : ¬(DiscreteTopology (sp74)) :=
  have _h817 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact915 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(TopologicalSpace.MetrizableSpace (sp74)) :=
  have _h820 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h821 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact433 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp74)) :=
  have _h824 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h825 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic97 _ _ _ Shared00.fact434 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(TopologyByExample.CountablyMetacompactSpace (sp74)) :=
  have _h828 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact913 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : ¬(CompactSpace (sp74)) :=
  have _h831 : Nonempty TopologyByExample.RadialPlane := condition360
  have _h832 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic100 _ _ _ Shared01.fact903 («conditional_rule.product-compact» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : ¬(ParacompactSpace (sp74)) :=
  have _h835 : Nonempty (WithTopology (ℝ) ⊤) := condition361
  propLogic28 _ _ Shared01.fact927 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.RadialPlane)) (Y := (WithTopology (ℝ) ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact392 : T0Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact741 Shared03.fact314
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : T1Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact735 Shared03.fact313
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : T2Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact734 Shared03.fact329
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : T25Space (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact274 Shared03.fact328
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact396 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact743
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : RegularSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact721 Shared03.fact325
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact398 : ¬(CompletelyRegularSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact744
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : ¬(NormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact727
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact400 : ¬(CompletelyNormalSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact260
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : ¬(PerfectlyNormalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact270
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : PreconnectedSpace (sp15) :=
  propLogic70 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact261 Shared03.fact307
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.PathPreconnectedSpace (sp15)) :=
  propLogic74 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact404 : ¬(TopologyByExample.ArcConnectedSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : ¬(LocallyConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(LocallyPathConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(TopologyByExample.BiconnectedSpace (sp15)) :=
  have _h870 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact261 Shared03.fact307
    Shared01.fact267 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(TopologyByExample.HasDispersionPoint (sp15)) :=
  propLogic1 _ _ fact408 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp15)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : TopologyByExample.StronglyConnectedSpace (sp15) :=
  propLogic72 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact720 Shared03.fact306
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact266
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TotallyDisconnectedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact272
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TotallySeparatedSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact273
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact414 : ¬(ZeroDimensionalSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact275
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(TopologyByExample.ScatteredSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact271
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact416 : ¬(DiscreteTopology (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact263
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(TopologicalSpace.MetrizableSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact252
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact418 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact253
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(TopologyByExample.CountablyMetacompactSpace (sp15)) :=
  propLogic71 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact420 : ¬(CompactSpace (sp15)) :=
  propLogic114 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : ¬(ParacompactSpace (sp15)) :=
  propLogic73 _ _ _ _ _ Shared03.fact737 Shared03.fact319 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : T0Space (sp34) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared02.fact538 Shared01.fact82
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(T1Space (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact83
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(T2Space (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact39
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(T25Space (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact65
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact66
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(RegularSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact51
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(CompletelyRegularSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact52
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(NormalSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact75
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(CompletelyNormalSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact50
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : ¬(PerfectlyNormalSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact77
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : PreconnectedSpace (sp34) :=
  propLogic185 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared02.fact530 Shared01.fact54
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : TopologyByExample.PathPreconnectedSpace (sp34) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared02.fact529 Shared01.fact53
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : ¬(TopologyByExample.ArcConnectedSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact36
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : ¬(LocallyConnectedSpace (sp34)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : ¬(LocallyPathConnectedSpace (sp34)) :=
  propLogic186 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact70
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

private theorem fact438 : ¬(TopologyByExample.UltraconnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact74
    («conditional_rule.wedge-ultraconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologyByExample.HasDispersionPoint (sp34)) :=
  propLogic141 _ _ _ _ fact433 fact436 fact438 (fun _ _ h3 ↦
    «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X :=
    (sp34)) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : ¬(TopologyByExample.BiconnectedSpace (sp34)) :=
  propLogic175 _ _ _ _ fact423 fact439 fact430 (fun h1 _ h3 ↦
    «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X := (sp34))
    (h1 := h1) (h3 := h3))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : TopologyByExample.StronglyConnectedSpace (sp34) :=
  propLogic184 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared02.fact536 Shared01.fact71
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact85
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(TotallyDisconnectedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact84
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(TotallySeparatedSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact86
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(ZeroDimensionalSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact63
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(TopologyByExample.ScatteredSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact80
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(DiscreteTopology (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact64
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologicalSpace.MetrizableSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact40
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact41
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(TopologyByExample.CountablyMetacompactSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact61
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact451 : ¬(CompactSpace (sp34)) :=
  propLogic192 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact38
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(ParacompactSpace (sp34)) :=
  propLogic191 _ _ _ _ _ Shared02.fact539 Shared01.fact69 Shared01.fact76
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.ClosedExtension (ℝ))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : TopologyByExample.HasClosedPoint
    TopologyByExample.HewittStarIndiscreteTail :=
    TopologyByExample.HewittStarIndiscreteTail.hasClosedPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : RegularSpace TopologyByExample.HewittStarIndiscreteTail :=
    TopologyByExample.HewittStarIndiscreteTail.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail :=
    TopologyByExample.HewittStarIndiscreteTail.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : PreconnectedSpace TopologyByExample.HewittStarIndiscreteTail :=
  propLogic3 _ _ fact455 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : LocallyPathConnectedSpace TopologyByExample.HewittStarIndiscreteTail :=
    TopologyByExample.HewittStarIndiscreteTail.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail :=
  propLogic41 _ _ _ fact456 fact457 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
    TopologyByExample.HewittStarIndiscreteTail.not_arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(T2Space TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic10 _ _ _ fact458 fact459 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(T25Space TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact460 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : ¬(T0Space TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic66 _ _ _ fact454 fact461 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : ¬(T0Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact462 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : ¬(T1Space TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact462 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : ¬(T1Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact464 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : ¬(T2Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact460 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : ¬(T25Space (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact461 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

private theorem fact468 : ¬(Subsingleton TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact459 (fun _ ↦ «conditional_rule.subsingleton-implies-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic12 _ _ _ fact455 fact468 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact469
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : RegularSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact453 Shared01.fact1145 fact454 Shared01.fact1152
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(CompletelyRegularSpace TopologyByExample.HewittStarIndiscreteTail) :=
    TopologyByExample.HewittStarIndiscreteTail.not_completelyRegularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact472
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

private theorem fact474 : R0Space TopologyByExample.HewittStarIndiscreteTail :=
  propLogic3 _ _ fact454 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(NormalSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic39 _ _ _ fact474 fact472 (fun _ _ ↦
    «conditional_rule.normal-r0-implies-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(NormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact475 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(CompletelyNormalSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic0 _ _ fact475 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact477
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(PerfectlyNormalSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact477 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact479
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : PreconnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ fact453 Shared01.fact1145 fact456 Shared01.fact1142
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact453 Shared01.fact1145 fact458 Shared01.fact1150
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact483 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact459 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact484 : ¬(LocallyConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact453 Shared01.fact1145 Shared01.fact1147
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ fact453 Shared01.fact1145 Shared01.fact1148
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic75 _ _ _ _ fact454 fact458 fact459 (fun _ _ _ ↦
    «conditional_rule.regular-path-connected-locally-arc-connected-implies-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact486
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition488 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := by
  have h1019 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := inferInstance
  exact h1019

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h1020 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := condition488
  propLogic110 _ _ _ _ _ _ fact453 Shared01.fact1145 fact456 Shared01.fact1142 Shared01.fact1146
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact489 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : TopologyByExample.StronglyConnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ fact453 Shared01.fact1145 fact455 Shared01.fact1153
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(WeaklyLocallyCompactSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic27 _ _ _ fact454 fact472 (fun _ _ ↦
    «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(DiscreteTopology TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic0 _ _ fact492 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : ¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic10 _ _ _ fact457 fact493 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact494
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : ¬(TotallyDisconnectedSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic9 _ _ _ fact456 fact468 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact496
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : ¬(TotallySeparatedSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact496 (fun _ ↦ «conditional_rule.totally-separated-implies-totally-disconnected»
    (X := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact498
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(ZeroDimensionalSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic1 _ _ fact472 (fun _ ↦ «conditional_rule.zero-dimensional-implies-completely-regular» (X
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact500
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedRudinArc)
    (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : ¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic0 _ _ fact462 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact502 («conditional_rule.wedge-scattered» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(DiscreteTopology (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact493 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic0 _ _ fact460 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact505 («conditional_rule.wedge-metrizable» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic0 _ _ fact505 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact507
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic192 _ _ _ _ _ fact453 Shared01.fact1145 Shared01.fact1144
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(CompactSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic0 _ _ fact492 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(CompactSpace (sp1)) :=
  propLogic187 _ _ _ _ _ fact453 Shared01.fact1145 fact510 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(ParacompactSpace TopologyByExample.HewittStarIndiscreteTail) :=
  propLogic39 _ _ _ fact454 fact475 (fun _ _ ↦
    «conditional_rule.paracompact-regular-implies-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(ParacompactSpace (sp1)) :=
  propLogic186 _ _ _ _ _ fact453 Shared01.fact1145 fact512 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedRudinArc) (TopologyByExample.HewittCondensedComb))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : ¬(T0Space (sp57)) :=
  have _h1071 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1072 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : ¬(T1Space (sp57)) :=
  have _h1075 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1076 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(T2Space (sp57)) :=
  have _h1079 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1080 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic97 _ _ _ Shared03.fact636 («conditional_rule.product-t2» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(T25Space (sp57)) :=
  have _h1083 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1084 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic97 _ _ _ Shared03.fact663 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp57)) :=
  have _h1087 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1088 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact315 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : RegularSpace (sp57) :=
  propLogic5 _ _ _ Shared03.fact325 Shared03.fact704 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(CompletelyRegularSpace (sp57)) :=
  have _h1093 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1094 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact316 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(NormalSpace (sp57)) :=
  have _h1097 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact311 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(CompletelyNormalSpace (sp57)) :=
  have _h1100 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact312 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(PerfectlyNormalSpace (sp57)) :=
  have _h1103 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact322 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : PreconnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared03.fact307 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : ¬(TopologyByExample.PathPreconnectedSpace (sp57)) :=
  have _h1108 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1109 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact299 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : ¬(TopologyByExample.ArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact525 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : LocallyConnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared03.fact305 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(LocallyPathConnectedSpace (sp57)) :=
  have _h1116 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1117 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact308 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp57)) :=
  propLogic0 _ _ fact528 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologyByExample.BiconnectedSpace (sp57)) :=
  propLogic167 _ _ _ Shared03.fact298 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TopologyByExample.HasDispersionPoint (sp57)) :=
  propLogic1 _ _ fact530 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp57)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : TopologyByExample.StronglyConnectedSpace (sp57) :=
  propLogic5 _ _ _ Shared03.fact306 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp57)) :=
  have _h1128 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1129 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic97 _ _ _ Shared03.fact659 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TotallyDisconnectedSpace (sp57)) :=
  have _h1132 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1133 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact326 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TotallySeparatedSpace (sp57)) :=
  have _h1136 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1137 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact330 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(ZeroDimensionalSpace (sp57)) :=
  have _h1140 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1141 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact331 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.ScatteredSpace (sp57)) :=
  have _h1144 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1145 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact327 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(DiscreteTopology (sp57)) :=
  have _h1148 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact317 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologicalSpace.MetrizableSpace (sp57)) :=
  have _h1151 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1152 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact323 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp57)) :=
  have _h1155 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1156 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact309 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : ¬(TopologyByExample.CountablyMetacompactSpace (sp57)) :=
  have _h1159 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact301 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(CompactSpace (sp57)) :=
  have _h1162 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1163 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic100 _ _ _ Shared03.fact304 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(ParacompactSpace (sp57)) :=
  have _h1166 : Nonempty (WithTopology Bool ⊤) := condition41
  propLogic28 _ _ Shared03.fact324 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))
    :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.HewittCondensedRudinArc)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : ¬(T0Space (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact462 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(T1Space (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact464 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(T2Space (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact460 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(T25Space (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact461 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact469 («conditional_rule.wedge-functionally-hausdorff»
    (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : RegularSpace (sp0) :=
  propLogic184 _ _ _ _ _ fact453 fact544 fact454 Shared00.fact1091
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact472 («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(NormalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact475 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact477 («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact479 («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : PreconnectedSpace (sp0) :=
  propLogic185 _ _ _ _ _ fact453 fact544 fact456 Shared00.fact1080
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ fact453 fact544 fact458 Shared00.fact1089
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarIndiscreteTail)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact459 («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : LocallyConnectedSpace TopologyByExample.HewittStarIndiscreteTail :=
  propLogic3 _ _ fact457 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : LocallyConnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ fact453 fact544 fact558 Shared00.fact1086
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarIndiscreteTail))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(LocallyPathConnectedSpace (sp0)) :=
  propLogic191 _ _ _ _ _ fact453 fact544 Shared00.fact1087
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact486 («conditional_rule.wedge-locally-arc-connected» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  have _h1205 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := condition488
  propLogic110 _ _ _ _ _ _ fact453 fact544 fact456 Shared00.fact1080 Shared00.fact1083
    («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact562 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : TopologyByExample.StronglyConnectedSpace (sp0) :=
  propLogic184 _ _ _ _ _ fact453 fact544 fact455 Shared00.fact1092
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact494
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact496 («conditional_rule.wedge-totally-disconnected» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact498 («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact500 («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact502 («conditional_rule.wedge-scattered» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(DiscreteTopology (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact493 («conditional_rule.wedge-discrete» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact505 («conditional_rule.wedge-metrizable» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact507 («conditional_rule.wedge-completely-metrizable» (X
    := (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic192 _ _ _ _ _ fact453 fact544 Shared00.fact1082
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : ¬(CompactSpace (sp0)) :=
  propLogic187 _ _ _ _ _ fact453 fact544 fact510 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : ¬(ParacompactSpace (sp0)) :=
  propLogic186 _ _ _ _ _ fact453 fact544 fact512 («conditional_rule.wedge-paracompact» (X :=
    (TopologyByExample.HewittStarIndiscreteTail)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittCondensedRudinArc))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(T0Space (sp17)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact453 fact462 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(T1Space (sp17)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact453 fact464 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(T2Space (sp17)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact453 fact460 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(T25Space (sp17)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact453 fact461 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : RegularSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact257 fact454
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(NormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact246 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : PreconnectedSpace (sp17) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact225 fact456
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : TopologyByExample.PathPreconnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact256 fact458
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 fact453 fact459 («conditional_rule.wedge-arc-connected» (X
    := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : LocallyConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact231 fact558
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : LocallyPathConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact227 fact457
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact453 fact486
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  have _h1266 : Nontrivial TopologyByExample.HewittStarIndiscreteTail := condition488
  propLogic69 _ _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact225 fact456 Shared03.fact254
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact592 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : TopologyByExample.StronglyConnectedSpace (sp17) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact224 fact455
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(DiscreteTopology (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(TopologyByExample.CountablyMetacompactSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : ¬(CompactSpace (sp17)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : ¬(ParacompactSpace (sp17)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact453 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : TopologyByExample.HasClosedPoint
    TopologyByExample.HewittStarIndiscreteLoop :=
    TopologyByExample.HewittStarIndiscreteLoop.hasClosedPoint

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : RegularSpace TopologyByExample.HewittStarIndiscreteLoop :=
    TopologyByExample.HewittStarIndiscreteLoop.regularSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : LocallyPathConnectedSpace TopologyByExample.HewittStarIndiscreteLoop :=
    TopologyByExample.HewittStarIndiscreteLoop.locallyPathConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
    TopologyByExample.HewittStarIndiscreteLoop.not_locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(T2Space TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic10 _ _ _ fact608 fact609 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(T25Space TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact610 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(T0Space TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic66 _ _ _ fact607 fact611 (fun _ _ ↦ «conditional_rule.t0-regular-implies-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(T0Space (sp14)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 fact606 fact612 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact614 : ¬(T1Space TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic1 _ _ fact612 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(T1Space (sp14)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 fact606 fact614 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(T2Space (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact229 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(T25Space (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact233 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact220
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(RegularSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact227 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact216
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(NormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact213 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact214
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact205
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop :=
    TopologyByExample.HewittStarIndiscreteLoop.stronglyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : PreconnectedSpace TopologyByExample.HewittStarIndiscreteLoop :=
  propLogic3 _ _ fact624 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : PreconnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact218 fact625
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop :=
    TopologyByExample.HewittStarIndiscreteLoop.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop :=
  propLogic4 _ _ fact627 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : TopologyByExample.PathPreconnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact217 fact628
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : TopologyByExample.ArcConnectedSpace (sp14) :=
  propLogic70 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact196 fact627
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : LocallyConnectedSpace TopologyByExample.HewittStarIndiscreteLoop :=
  propLogic3 _ _ fact608 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : LocallyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact224 fact631
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : LocallyPathConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact225 fact608
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 fact606 fact609
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition635 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := by
  have h1341 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := inferInstance
  exact h1341

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h1342 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := condition635
  propLogic69 _ _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact218 fact625 Shared00.fact223
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact636 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : TopologyByExample.StronglyConnectedSpace (sp14) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact209 fact624
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact231
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact230
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact232
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact234
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact228
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(DiscreteTopology (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact201
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact206
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact207
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : ¬(CompactSpace (sp14)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact204
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(ParacompactSpace (sp14)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 fact606 Shared00.fact226
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(T0Space (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact606 fact612 («conditional_rule.wedge-t0» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(T1Space (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact606 fact614 («conditional_rule.wedge-t1» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(T2Space (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact606 fact610 («conditional_rule.wedge-t2» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : ¬(T25Space (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact606 fact611 («conditional_rule.wedge-urysohn» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : RegularSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact257 fact607
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(NormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact246 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : PreconnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact225 fact625
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact256 fact628
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : TopologyByExample.ArcConnectedSpace (sp16) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact229 fact627
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : LocallyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact231 fact631
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : LocallyPathConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact227 fact608
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 fact606 fact609
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  have _h1403 : Nontrivial TopologyByExample.HewittStarIndiscreteLoop := condition635
  propLogic69 _ _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact225 fact625 Shared03.fact254
    («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact666 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : TopologyByExample.StronglyConnectedSpace (sp16) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact224 fact624
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(DiscreteTopology (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact675 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(TopologyByExample.CountablyMetacompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(CompactSpace (sp16)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : ¬(ParacompactSpace (sp16)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 fact606 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : T0Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact248 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : T1Space (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact230 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(T2Space (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(T25Space (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact249
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(RegularSpace (sp25)) :=
  propLogic74 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(CompletelyRegularSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact250
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(NormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact246
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(CompletelyNormalSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact247
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(PerfectlyNormalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact240
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : PreconnectedSpace (sp25) :=
  propLogic70 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact225 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : TopologyByExample.PathPreconnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact256 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologyByExample.ArcConnectedSpace (sp25)) :=
  propLogic71 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : LocallyConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact231 Shared01.fact296
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : LocallyPathConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact227 Shared01.fact295
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : TopologyByExample.LocallyArcConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact228 Shared01.fact282
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition696 : Nontrivial TopologyByExample.HewittTelophase := by
  have h1464 : Nontrivial TopologyByExample.HewittTelophase := inferInstance
  exact h1464

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : ¬(TopologyByExample.BiconnectedSpace (sp25)) :=
  have _h1465 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact225 Shared01.fact288
    Shared03.fact254 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact698 : ¬(TopologyByExample.HasDispersionPoint (sp25)) :=
  propLogic1 _ _ fact697 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp25)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : TopologyByExample.StronglyConnectedSpace (sp25) :=
  propLogic72 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact224 Shared01.fact281
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact260
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(TotallyDisconnectedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact258
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ¬(TotallySeparatedSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact261
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ¬(ZeroDimensionalSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact263
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittCondensedRudinArc))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : ¬(TopologyByExample.ScatteredSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact259
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact705 : ¬(DiscreteTopology (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact251
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(TopologicalSpace.MetrizableSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact241
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact242
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact708 : ¬(TopologyByExample.CountablyMetacompactSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact235
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedRudinArc)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(CompactSpace (sp25)) :=
  propLogic114 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact238
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(ParacompactSpace (sp25)) :=
  propLogic73 _ _ _ _ _ Shared03.fact253 Shared01.fact294 Shared03.fact255
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittCondensedRudinArc)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : T0Space (sp53) :=
  propLogic137 _ _ _ Shared03.fact1152 Shared03.fact314 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : T1Space (sp53) :=
  propLogic137 _ _ _ Shared03.fact1165 Shared03.fact313 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : T2Space (sp53) :=
  propLogic137 _ _ _ Shared03.fact1141 Shared03.fact329 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : T25Space (sp53) :=
  propLogic137 _ _ _ Shared03.fact1173 Shared03.fact328 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact715 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact315 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : RegularSpace (sp53) :=
  propLogic137 _ _ _ Shared03.fact1143 Shared03.fact325 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(CompletelyRegularSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact316 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : ¬(NormalSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact311 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(CompletelyNormalSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact312 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(PerfectlyNormalSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact322 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

private theorem condition721 : Nonempty TopologyByExample.OmegaOne := by
  have h1514 : Nonempty TopologyByExample.OmegaOne := inferInstance
  exact h1514

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(PreconnectedSpace (sp53)) :=
  have _h1515 : Nonempty TopologyByExample.OmegaOne := condition721
  have _h1516 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(TopologyByExample.PathPreconnectedSpace (sp53)) :=
  have _h1519 : Nonempty TopologyByExample.OmegaOne := condition721
  have _h1520 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.OmegaOne)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(TopologyByExample.ArcConnectedSpace (sp53)) :=
  propLogic0 _ _ fact723 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : ¬(LocallyConnectedSpace (sp53)) :=
  propLogic68 _ _ _ Shared01.fact563 («conditional_rule.sum-locally-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : ¬(LocallyPathConnectedSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact308 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact321 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(TopologyByExample.BiconnectedSpace (sp53)) :=
  propLogic0 _ _ fact722 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TopologyByExample.HasDispersionPoint (sp53)) :=
  propLogic1 _ _ fact728 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp53)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(TopologyByExample.StronglyConnectedSpace (sp53)) :=
  have _h1535 : Nonempty TopologyByExample.OmegaOne := condition721
  have _h1536 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (TopologyByExample.OmegaOne))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : TopologyByExample.TotallyPathDisconnectedSpace (sp53) :=
  propLogic137 _ _ _ Shared03.fact1170 Shared03.fact297
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.OmegaOne)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TotallyDisconnectedSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact326 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : ¬(TotallySeparatedSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact330 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : ¬(ZeroDimensionalSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact331 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(TopologyByExample.ScatteredSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact327 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(DiscreteTopology (sp53)) :=
  propLogic93 _ _ _ Shared03.fact317 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologicalSpace.MetrizableSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact323 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact309 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.CountablyMetacompactSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact301 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(CompactSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact304 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(ParacompactSpace (sp53)) :=
  propLogic93 _ _ _ Shared03.fact324 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.OmegaOne)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : T0Space (sp45) :=
  propLogic5 _ _ _ Shared03.fact314 Shared00.fact570 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : T1Space (sp45) :=
  propLogic5 _ _ _ Shared03.fact313 Shared00.fact551 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : T2Space (sp45) :=
  propLogic5 _ _ _ Shared03.fact329 Shared00.fact548 (fun _ _ ↦
    «conditional_rule.product-t2.forward» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : T25Space (sp45) :=
  propLogic5 _ _ _ Shared03.fact328 Shared00.fact573 (fun _ _ ↦
    «conditional_rule.product-urysohn.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

private theorem condition746 : Nonempty TopologyByExample.KnasterKuratowskiFan := by
  have h1570 : Nonempty TopologyByExample.KnasterKuratowskiFan := inferInstance
  exact h1570

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp45)) :=
  have _h1569 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1571 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact315 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : RegularSpace (sp45) :=
  propLogic5 _ _ _ Shared03.fact325 Shared00.fact566 (fun _ _ ↦
    «conditional_rule.product-regular.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : ¬(CompletelyRegularSpace (sp45)) :=
  have _h1576 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1577 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact316 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : ¬(NormalSpace (sp45)) :=
  have _h1580 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic28 _ _ Shared03.fact311 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(CompletelyNormalSpace (sp45)) :=
  have _h1583 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic28 _ _ Shared03.fact312 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : ¬(PerfectlyNormalSpace (sp45)) :=
  have _h1586 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic28 _ _ Shared03.fact322 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : PreconnectedSpace (sp45) :=
  propLogic5 _ _ _ Shared03.fact307 Shared00.fact554 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(TopologyByExample.PathPreconnectedSpace (sp45)) :=
  have _h1591 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1592 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact299 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(TopologyByExample.ArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact754 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(LocallyConnectedSpace (sp45)) :=
  have _h1597 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1598 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic97 _ _ _ Shared00.fact537 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(LocallyPathConnectedSpace (sp45)) :=
  have _h1601 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1602 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact308 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp45)) :=
  propLogic0 _ _ fact757 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(TopologyByExample.BiconnectedSpace (sp45)) :=
  propLogic167 _ _ _ Shared03.fact298 Shared00.fact539
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(TopologyByExample.HasDispersionPoint (sp45)) :=
  propLogic1 _ _ fact759 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp45)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(TopologyByExample.StronglyConnectedSpace (sp45)) :=
  have _h1611 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1612 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic97 _ _ _ Shared00.fact569 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : TopologyByExample.TotallyPathDisconnectedSpace (sp45) :=
  propLogic5 _ _ _ Shared03.fact297 Shared00.fact550 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TotallyDisconnectedSpace (sp45)) :=
  have _h1617 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1618 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact326 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(TotallySeparatedSpace (sp45)) :=
  have _h1621 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1622 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact330 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : ¬(ZeroDimensionalSpace (sp45)) :=
  have _h1625 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1626 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact331 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(TopologyByExample.ScatteredSpace (sp45)) :=
  have _h1629 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1630 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact327 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(DiscreteTopology (sp45)) :=
  have _h1633 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic28 _ _ Shared03.fact317 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologicalSpace.MetrizableSpace (sp45)) :=
  have _h1636 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1637 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact323 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp45)) :=
  have _h1640 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1641 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact309 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TopologyByExample.CountablyMetacompactSpace (sp45)) :=
  have _h1644 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic28 _ _ Shared03.fact301 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(CompactSpace (sp45)) :=
  have _h1647 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1648 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic100 _ _ _ Shared03.fact304 («conditional_rule.product-compact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(ParacompactSpace (sp45)) :=
  have _h1651 : Nonempty TopologyByExample.KnasterKuratowskiFan := condition746
  propLogic28 _ _ Shared03.fact324 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KnasterKuratowskiFan)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : T0Space (sp60) :=
  propLogic138 _ _ _ Shared02.fact202 Shared03.fact314 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : T1Space (sp60) :=
  propLogic138 _ _ _ Shared02.fact183 Shared03.fact313 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(T2Space (sp60)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(T25Space (sp60)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(RegularSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : ¬(CompletelyRegularSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(NormalSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ¬(CompletelyNormalSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact782 : ¬(PerfectlyNormalSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

private theorem condition783 : Nonempty (CofiniteTopology ℕ) := by
  have h1675 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h1675
  have h1674 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h1675
    exact (inferInstance))
  exact h1674

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(PreconnectedSpace (sp60)) :=
  have _h1676 : Nonempty (CofiniteTopology ℕ) := condition783
  have _h1677 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ¬(TopologyByExample.PathPreconnectedSpace (sp60)) :=
  have _h1680 : Nonempty (CofiniteTopology ℕ) := condition783
  have _h1681 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ¬(TopologyByExample.ArcConnectedSpace (sp60)) :=
  propLogic0 _ _ fact785 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : LocallyConnectedSpace (sp60) :=
  propLogic138 _ _ _ Shared02.fact199 Shared03.fact305 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(LocallyPathConnectedSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(TopologyByExample.BiconnectedSpace (sp60)) :=
  propLogic0 _ _ fact784 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(TopologyByExample.HasDispersionPoint (sp60)) :=
  propLogic8 _ _ _ fact787 fact785 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp60)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(TopologyByExample.StronglyConnectedSpace (sp60)) :=
  have _h1696 : Nonempty (CofiniteTopology ℕ) := condition783
  have _h1697 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : TopologyByExample.TotallyPathDisconnectedSpace (sp60) :=
  propLogic138 _ _ _ Shared02.fact207 Shared03.fact297
    («conditional_rule.sum-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(TotallyDisconnectedSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(TotallySeparatedSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(ZeroDimensionalSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(TopologyByExample.ScatteredSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(DiscreteTopology (sp60)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(TopologicalSpace.MetrizableSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp60)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : ¬(TopologyByExample.CountablyMetacompactSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact301 («conditional_rule.sum-countably-metacompact» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : ¬(CompactSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact304 («conditional_rule.sum-compact» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : ¬(ParacompactSpace (sp60)) :=
  propLogic97 _ _ _ Shared03.fact324 («conditional_rule.sum-paracompact» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : T0Space (sp52) :=
  propLogic137 _ _ _ Shared02.fact839 Shared03.fact314 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : T1Space (sp52) :=
  propLogic137 _ _ _ Shared02.fact799 Shared03.fact313 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : T2Space (sp52) :=
  propLogic137 _ _ _ Shared02.fact798 Shared03.fact329 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(T25Space (sp52)) :=
  propLogic68 _ _ _ Shared01.fact483 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact315 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(RegularSpace (sp52)) :=
  propLogic68 _ _ _ Shared02.fact807 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(CompletelyRegularSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact316 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(NormalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact311 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(CompletelyNormalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact312 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(PerfectlyNormalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact322 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition814 : Nonempty TopologyByExample.KirchSpace := by
  have h1742 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h1742

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(PreconnectedSpace (sp52)) :=
  have _h1743 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h1744 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(TopologyByExample.PathPreconnectedSpace (sp52)) :=
  have _h1747 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h1748 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (TopologyByExample.KirchSpace)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.ArcConnectedSpace (sp52)) :=
  propLogic0 _ _ fact816 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact818 : LocallyConnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact826 Shared03.fact305 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(LocallyPathConnectedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact308 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact321 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(TopologyByExample.BiconnectedSpace (sp52)) :=
  propLogic0 _ _ fact815 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TopologyByExample.HasDispersionPoint (sp52)) :=
  propLogic8 _ _ _ fact818 fact816 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp52)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : ¬(TopologyByExample.StronglyConnectedSpace (sp52)) :=
  have _h1763 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h1764 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : TopologyByExample.TotallyPathDisconnectedSpace (sp52) :=
  propLogic137 _ _ _ Shared02.fact800 Shared03.fact297
    («conditional_rule.sum-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(TotallyDisconnectedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact326 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(TotallySeparatedSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact330 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(ZeroDimensionalSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact331 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(TopologyByExample.ScatteredSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact327 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ¬(DiscreteTopology (sp52)) :=
  propLogic93 _ _ _ Shared03.fact317 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(TopologicalSpace.MetrizableSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact323 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact309 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(TopologyByExample.CountablyMetacompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact301 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(CompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact304 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(ParacompactSpace (sp52)) :=
  propLogic93 _ _ _ Shared03.fact324 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : T0Space (sp39) :=
  propLogic178 _ _ Shared03.fact314 Shared03.fact314 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : T1Space (sp39) :=
  propLogic178 _ _ Shared03.fact313 Shared03.fact313 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : T2Space (sp39) :=
  propLogic178 _ _ Shared03.fact329 Shared03.fact329 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : T25Space (sp39) :=
  propLogic178 _ _ Shared03.fact328 Shared03.fact328 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact315 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : RegularSpace (sp39) :=
  propLogic178 _ _ Shared03.fact325 Shared03.fact325 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : ¬(CompletelyRegularSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact316 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : ¬(NormalSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact311 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(CompletelyNormalSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact312 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact322 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(PreconnectedSpace (sp39)) :=
  have _h1809 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1810 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(TopologyByExample.PathPreconnectedSpace (sp39)) :=
  have _h1813 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1814 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologyByExample.ArcConnectedSpace (sp39)) :=
  propLogic0 _ _ fact846 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : LocallyConnectedSpace (sp39) :=
  propLogic178 _ _ Shared03.fact305 Shared03.fact305 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(LocallyPathConnectedSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact308 («conditional_rule.sum-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact321 («conditional_rule.sum-locally-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(TopologyByExample.BiconnectedSpace (sp39)) :=
  propLogic0 _ _ fact845 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.HasDispersionPoint (sp39)) :=
  propLogic8 _ _ _ fact848 fact846 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact853 : ¬(TopologyByExample.StronglyConnectedSpace (sp39)) :=
  have _h1829 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  have _h1830 : Nonempty TopologyByExample.HewittTPDRudinBernstein.Space := condition42
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : TopologyByExample.TotallyPathDisconnectedSpace (sp39) :=
  propLogic178 _ _ Shared03.fact297 Shared03.fact297
    («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TotallyDisconnectedSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact326 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TotallySeparatedSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact330 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : ¬(ZeroDimensionalSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact331 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(TopologyByExample.ScatteredSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact327 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : ¬(DiscreteTopology (sp39)) :=
  propLogic179 _ _ Shared03.fact317 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : ¬(TopologicalSpace.MetrizableSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact323 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact309 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(TopologyByExample.CountablyMetacompactSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact301 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(CompactSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact304 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(ParacompactSpace (sp39)) :=
  propLogic179 _ _ Shared03.fact324 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : T0Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact202 Shared03.fact314
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : T1Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact183 Shared03.fact313
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(T2Space (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(T25Space (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(RegularSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact872 : ¬(NormalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : PreconnectedSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact189 Shared03.fact307
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : LocallyConnectedSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact199 Shared03.fact305
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact881 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  have _h1887 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := condition16
  propLogic69 _ _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact189 Shared03.fact307
    Shared02.fact196 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic1 _ _ fact881 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : TopologyByExample.StronglyConnectedSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact177 Shared03.fact306
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : TopologyByExample.TotallyPathDisconnectedSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact207 Shared03.fact297
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact888 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : ¬(DiscreteTopology (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(TopologyByExample.CountablyMetacompactSpace (sp35)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(CompactSpace (sp35)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : ¬(ParacompactSpace (sp35)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared03.fact319 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : T0Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact314 Shared02.fact839
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : T1Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact313 Shared02.fact799
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : T2Space (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact329 Shared02.fact798
    («conditional_rule.wedge-t2» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(T25Space (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared01.fact483
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact315
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(RegularSpace (sp24)) :=
  propLogic74 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared02.fact807
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact316
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(NormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact311
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact312
    («conditional_rule.wedge-completely-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact322
    («conditional_rule.wedge-perfectly-normal» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact905 : PreconnectedSpace (sp24) :=
  propLogic70 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact307 Shared02.fact820
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : ¬(TopologyByExample.PathPreconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact299
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact300
    («conditional_rule.wedge-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : LocallyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact305 Shared02.fact826
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact909 : ¬(LocallyPathConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact308
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact321
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  have _h1948 : Nontrivial TopologyByExample.HewittTPDRudinBernstein.Space := condition16
  propLogic69 _ _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact307 Shared02.fact820
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-right» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic1 _ _ fact911 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : TopologyByExample.StronglyConnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact306 Shared01.fact494
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : TopologyByExample.TotallyPathDisconnectedSpace (sp24) :=
  propLogic72 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact297 Shared02.fact800
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact326
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact330
    («conditional_rule.wedge-totally-separated» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact331
    («conditional_rule.wedge-zero-dimensional» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact327
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(DiscreteTopology (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact317
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact323
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact309
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact922 : ¬(TopologyByExample.CountablyMetacompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact301
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(CompactSpace (sp24)) :=
  propLogic114 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact304
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(ParacompactSpace (sp24)) :=
  propLogic73 _ _ _ _ _ Shared03.fact319 Shared01.fact485 Shared03.fact324
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTPDRudinBernstein.Space))
    (Y := (TopologyByExample.KirchSpace)))

private theorem fact925 : ¬(IndiscreteTopology TopologyByExample.HewittTPDRudinBernstein.Space) :=
  propLogic0 _ _ Shared03.fact299 (fun _ ↦ «conditional_rule.indiscrete-implies-path-connected» (X
    := (TopologyByExample.HewittTPDRudinBernstein.Space)))

private theorem fact926 : ¬(PreirreducibleSpace TopologyByExample.HewittTPDRudinBernstein.Space) :=
  propLogic38 _ _ _ Shared03.fact325 fact925 (fun _ _ ↦
    «conditional_rule.hyperconnected-regular-implies-indiscrete» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : ¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittTPDRudinBernstein.Space) :=
  propLogic53 _ _ _ _ Shared03.fact313 Shared03.fact305 fact926 (fun _ _ _ ↦
    «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X :=
    (TopologyByExample.HewittTPDRudinBernstein.Space)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : T0Space (sp42) :=
  propLogic5 _ _ _ Shared02.fact839 Shared01.fact1057 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (TopologyByExample.KirchSpace)) (Y := (sp70)))

private theorem condition929 : Nonempty (sp70) := by
  have h1986 : Nonempty (sp70) := inferInstance
  exact h1986

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(T1Space (sp42)) :=
  have _h1985 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h1987 : Nonempty (sp70) := condition929
  propLogic97 _ _ _ Shared01.fact1064 («conditional_rule.product-t1» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(T2Space (sp70)) :=
  propLogic32 _ _ Shared02.fact550 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.IntegerBroom)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(T2Space (sp42)) :=
  have _h1992 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h1993 : Nonempty (sp70) := condition929
  propLogic97 _ _ _ fact931 («conditional_rule.product-t2» (X := (TopologyByExample.KirchSpace)) (Y
    := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(T25Space (sp42)) :=
  have _h1996 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h1997 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact483 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  have _h2000 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2001 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact484 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(RegularSpace (sp42)) :=
  have _h2004 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2005 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared02.fact807 («conditional_rule.product-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(CompletelyRegularSpace (sp42)) :=
  have _h2008 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2009 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared02.fact808 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(NormalSpace (sp42)) :=
  have _h2012 : Nonempty (sp70) := condition929
  propLogic28 _ _ Shared02.fact809 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(CompletelyNormalSpace (sp42)) :=
  have _h2015 : Nonempty (sp70) := condition929
  propLogic28 _ _ Shared02.fact810 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(PerfectlyNormalSpace (sp42)) :=
  have _h2018 : Nonempty (sp70) := condition929
  propLogic28 _ _ Shared01.fact492 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : PreconnectedSpace (sp42) :=
  propLogic5 _ _ _ Shared02.fact820 Shared01.fact1045 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (TopologyByExample.KirchSpace)) (Y :=
    (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(TopologyByExample.PathPreconnectedSpace (sp42)) :=
  have _h2023 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2024 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact491 («conditional_rule.product-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(TopologyByExample.ArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact941 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(LocallyConnectedSpace (sp42)) :=
  have _h2029 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2030 : Nonempty (sp70) := condition929
  propLogic97 _ _ _ Shared01.fact1051 («conditional_rule.product-locally-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(LocallyPathConnectedSpace (sp42)) :=
  have _h2033 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2034 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared02.fact828 («conditional_rule.product-locally-path-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp42)) :=
  propLogic0 _ _ fact944 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(TopologyByExample.BiconnectedSpace (sp42)) :=
  propLogic167 _ _ _ Shared02.fact822 Shared01.fact1055
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologyByExample.HasDispersionPoint (sp42)) :=
  propLogic1 _ _ fact946 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp42)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologyByExample.StronglyConnectedSpace (sp42)) :=
  have _h2043 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2044 : Nonempty (sp70) := condition929
  propLogic97 _ _ _ Shared01.fact1054 («conditional_rule.product-strongly-connected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp42)) :=
  have _h2047 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2048 : Nonempty (sp70) := condition929
  propLogic97 _ _ _ Shared01.fact1065 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact950 : ¬(TotallyDisconnectedSpace (sp42)) :=
  have _h2051 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2052 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact496 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : ¬(TotallySeparatedSpace (sp42)) :=
  have _h2055 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2056 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact497 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : ¬(ZeroDimensionalSpace (sp42)) :=
  have _h2059 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2060 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact498 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : ¬(TopologyByExample.ScatteredSpace (sp42)) :=
  have _h2063 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2064 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared02.fact836 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : ¬(DiscreteTopology (sp42)) :=
  have _h2067 : Nonempty (sp70) := condition929
  propLogic28 _ _ Shared02.fact823 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(TopologicalSpace.MetrizableSpace (sp42)) :=
  have _h2070 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2071 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact472 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp42)) :=
  have _h2074 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2075 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact473 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : TopologyByExample.CountablyMetacompactSpace (sp42) :=
  propLogic172 _ _ _ _ _ Shared01.fact481 Shared01.fact1043
    («conditional_rule.product-countably-metacompact-compact-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ¬(CompactSpace (sp42)) :=
  have _h2080 : Nonempty TopologyByExample.KirchSpace := condition814
  have _h2081 : Nonempty (sp70) := condition929
  propLogic100 _ _ _ Shared01.fact471 («conditional_rule.product-compact» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact959 : ¬(ParacompactSpace (sp42)) :=
  have _h2084 : Nonempty (sp70) := condition929
  propLogic28 _ _ Shared01.fact490 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.KirchSpace)) (Y := (sp70)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : T0Space (sp36) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact727 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : T1Space (sp36) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared03.fact371 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : ¬(T2Space (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : ¬(T25Space (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : ¬(RegularSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(NormalSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact284
    («conditional_rule.wedge-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : PreconnectedSpace (sp36) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared03.fact383 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : TopologyByExample.PathPreconnectedSpace (sp36) :=
  propLogic113 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared03.fact397 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : ¬(LocallyConnectedSpace (sp36)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared03.fact390
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared02.fact896
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared00.fact1056
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  have _h2119 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic110 _ _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared03.fact383 Shared01.fact288
    Shared00.fact1053 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.WarsawCircle)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic1 _ _ fact976 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(TopologyByExample.StronglyConnectedSpace (sp36)) :=
  propLogic149 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared00.fact1060
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : ¬(DiscreteTopology (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittTelophase :=
    TopologyByExample.HewittTelophase.countablyMetacompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic109 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared03.fact387 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(CompactSpace (sp36)) :=
  propLogic173 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact278
    («conditional_rule.wedge-compact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(ParacompactSpace (sp36)) :=
  propLogic112 _ _ _ _ _ Shared03.fact373 Shared01.fact294 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.WarsawCircle)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : T0Space (sp43) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact538 Shared00.fact133
    («conditional_rule.wedge-t0» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(T1Space (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact548
    («conditional_rule.wedge-t1» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(T2Space (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact550
    («conditional_rule.wedge-t2» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(T25Space (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact554
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp43)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact537
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(RegularSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact526
    («conditional_rule.wedge-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(CompletelyRegularSpace (sp43)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact527
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : NormalSpace (sp43) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact544 Shared03.fact469
    («conditional_rule.wedge-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : ¬(CompletelyNormalSpace (sp43)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact524
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : ¬(PerfectlyNormalSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact546
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : PreconnectedSpace (sp43) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact530 Shared03.fact439
    («conditional_rule.wedge-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : TopologyByExample.PathPreconnectedSpace (sp43) :=
  propLogic72 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact529 Shared03.fact438
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ¬(TopologyByExample.ArcConnectedSpace (sp43)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact518
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ¬(LocallyConnectedSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact534
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(LocallyPathConnectedSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact541
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact542
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

private theorem condition1007 : Nontrivial TopologyByExample.LongLine := by
  have h2180 : Nontrivial TopologyByExample.LongLine := inferInstance
  exact h2180

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(TopologyByExample.BiconnectedSpace (sp43)) :=
  have _h2181 : Nontrivial TopologyByExample.LongLine := condition1007
  propLogic69 _ _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact530 Shared03.fact439
    Shared02.fact540 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.IntegerBroom)) (Y := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(TopologyByExample.HasDispersionPoint (sp43)) :=
  propLogic1 _ _ fact1008 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp43)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(TopologyByExample.StronglyConnectedSpace (sp43)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact954
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact552
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y
    := (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(TotallyDisconnectedSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact551
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(TotallySeparatedSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact553
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(ZeroDimensionalSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact555
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(TopologyByExample.ScatteredSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact547
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : ¬(DiscreteTopology (sp43)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact535
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : ¬(TopologicalSpace.MetrizableSpace (sp43)) :=
  propLogic73 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact543
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp43)) :=
  propLogic114 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact523
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : TopologyByExample.CountablyMetacompactSpace (sp43) :=
  propLogic70 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared02.fact533 Shared03.fact449
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : ¬(CompactSpace (sp43)) :=
  propLogic71 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared03.fact414
    («conditional_rule.wedge-compact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(ParacompactSpace (sp43)) :=
  propLogic74 _ _ _ _ _ Shared02.fact539 Shared03.fact413 Shared03.fact472
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.IntegerBroom)) (Y :=
    (TopologyByExample.LongLine)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : T0Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact941 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : T1Space (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared00.fact657 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(T2Space (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact303
    («conditional_rule.wedge-t2» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(T25Space (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(RegularSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(CompletelyRegularSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(NormalSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact284
    («conditional_rule.wedge-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(CompletelyNormalSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(PerfectlyNormalSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : PreconnectedSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact437 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : TopologyByExample.PathPreconnectedSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact455 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(TopologyByExample.ArcConnectedSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : LocallyConnectedSpace (sp29) :=
  propLogic123 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact417 Shared01.fact296
    («conditional_rule.wedge-locally-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(LocallyPathConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact423
    («conditional_rule.wedge-locally-path-connected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact923
    («conditional_rule.wedge-locally-arc-connected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologyByExample.BiconnectedSpace (sp29)) :=
  have _h2242 : Nontrivial TopologyByExample.HewittTelophase := condition696
  propLogic69 _ _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact437 Shared01.fact288
    Shared00.fact640 («conditional_rule.wedge-not-biconnected-left» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(TopologyByExample.HasDispersionPoint (sp29)) :=
  propLogic1 _ _ fact1038 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp29)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(TopologyByExample.StronglyConnectedSpace (sp29)) :=
  propLogic124 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared00.fact655
    («conditional_rule.wedge-strongly-connected» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (OnePoint
    TopologyByExample.OpenLongRay)) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : ¬(TotallyDisconnectedSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : ¬(TotallySeparatedSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : ¬(ZeroDimensionalSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : ¬(TopologyByExample.ScatteredSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(DiscreteTopology (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : ¬(TopologicalSpace.MetrizableSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : TopologyByExample.CountablyMetacompactSpace (sp29) :=
  propLogic121 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared03.fact445 fact987
    («conditional_rule.wedge-countably-metacompact» (X := (OnePoint TopologyByExample.OpenLongRay))
    (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : ¬(CompactSpace (sp29)) :=
  propLogic122 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact278
    («conditional_rule.wedge-compact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : ¬(ParacompactSpace (sp29)) :=
  propLogic125 _ _ _ _ _ Shared03.fact408 Shared01.fact294 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (OnePoint TopologyByExample.OpenLongRay)) (Y :=
    (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(T0Space (sp46)) :=
  propLogic179 _ _ fact612 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(T1Space (sp46)) :=
  propLogic179 _ _ fact614 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(T2Space (sp46)) :=
  propLogic179 _ _ fact610 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(T25Space (sp46)) :=
  propLogic179 _ _ fact611 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic0 _ _ fact611 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp46)) :=
  propLogic179 _ _ fact1056 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : RegularSpace (sp46) :=
  propLogic178 _ _ fact607 fact607 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(IndiscreteTopology TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic66 _ _ _ fact627 fact609 (fun _ _ ↦
    «conditional_rule.indiscrete-arc-connected-implies-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(CompletelyRegularSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic2 _ _ _ fact624 fact1059 (fun _ _ ↦
    «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(CompletelyRegularSpace (sp46)) :=
  propLogic179 _ _ fact1060 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

private theorem fact1062 : R0Space TopologyByExample.HewittStarIndiscreteLoop :=
  propLogic3 _ _ fact607 (fun _ ↦ «conditional_rule.regular-implies-r0» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : ¬(TopologyByExample.UltraconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic10 _ _ _ fact1062 fact1059 (fun _ _ ↦
    «conditional_rule.ultraconnected-r0-implies-indiscrete» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(NormalSpace TopologyByExample.HewittStarIndiscreteLoop) :=
  propLogic8 _ _ _ fact624 fact1063 (fun _ _ ↦
    «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ¬(NormalSpace (sp46)) :=
  propLogic179 _ _ fact1064 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.HewittStarIndiscreteLoop)) (Y :=
    (TopologyByExample.HewittStarIndiscreteLoop)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06
