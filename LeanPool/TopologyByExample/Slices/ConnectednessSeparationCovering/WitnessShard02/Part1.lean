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
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CofiniteWithDiscreteTail
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CollapsedErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompactCantorBiconnected
public import LeanPool.TopologyByExample.Spaces.CompactUltrafilterSpaces
public import LeanPool.TopologyByExample.Spaces.CompactUncountableStar
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DispersionDouble
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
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

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp0 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp1 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp2 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp3 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.HewittTelophase)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp4 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp5 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp6 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp7 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp8 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp9 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp10 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp11 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUncountableStar) (ℝ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp12 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteWithDiscreteTail) (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp13 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp14 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.CofiniteWithDiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp15 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp16 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp17 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.CofiniteNatChain))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp18 := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp19 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinCone)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp20 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp21 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp22 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedComb)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp23 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp24 := (TopologyByExample.CofiniteWithDiscreteTail) ⊕
    (TopologyByExample.CofiniteWithDiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp25 := (TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp26 := (TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp27 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp28 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp29 := (TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp30 := (ℝ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp31 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp32 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp33 := (CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp34 := (TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp35 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp36 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (CofiniteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp37 := TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp38 := (CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp39 := TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUncountableStar) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp40 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp41 := TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp42 := (TopologyByExample.CofiniteRealChain) ⊕
    (TopologyByExample.CofiniteRealChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp43 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp44 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteRealChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp45 := (CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp46 := (TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp47 := TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CofiniteNatChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp48 := TopologyByExample.UniformCone
    (TopologyByExample.CofiniteWithDiscreteTail)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp49 := (TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp50 := (ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp51 := (TopologyByExample.CofiniteWithDiscreteTail) × (WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp52 := TopologyByExample.UniformCone
    (TopologyByExample.CofiniteRealChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp53 := (TopologyByExample.CompactUncountableStar) × (WithTopology
    Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp54 := (WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp55 := TopologyByExample.UniformCone
    (TopologyByExample.CofiniteNatChain)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp56 := (TopologyByExample.CompactUncountableStar) ⊕ (WithTopology
    (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp57 := (TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp58 := TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp59 := TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp60 := (CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp61 := (CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp62 := (CofiniteTopology ℕ) ⊕ (TopologyByExample.RadialPlane)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp63 := (CofiniteTopology ℕ) × (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp64 := (CofiniteTopology ℕ) ⊕ (TopologyByExample.KirchSpace)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp65 := TopologyByExample.UniformCone (CofiniteTopology ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp66 := (CofiniteTopology ℝ) × (ℝ × WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp67 := (TopologyByExample.CollapsedErdosInfinity) × (ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp68 := (TopologyByExample.CompactUncountableStar) ⊕ (ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp69 := (CofiniteTopology ℝ) × (Topology.WithUpper ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp70 := (CofiniteTopology ℕ) × (WithTopology Bool ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp71 := (CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp72 := (CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp73 := (CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp74 := (CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)

/-- A component space used in the witness certificates. -/
noncomputable abbrev sp75 := (CofiniteTopology ℕ) ⊕ (ℝ)

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact0 : T0Space (sp62) :=
  propLogic138 _ _ _ Shared02.fact202 Shared01.fact931 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1 : T1Space (sp62) :=
  propLogic138 _ _ _ Shared02.fact183 Shared01.fact920 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact2 : ¬(T2Space (sp62)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact3 : ¬(T25Space (sp62)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact4 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact5 : ¬(RegularSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact6 : ¬(CompletelyRegularSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact7 : ¬(NormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact8 : ¬(CompletelyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact9 : ¬(PerfectlyNormalSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition10 : Nonempty (CofiniteTopology ℕ) := by
  have h23 : Infinite ℕ := inferInstance
  let : Infinite ℕ := h23
  have h22 : Nonempty (CofiniteTopology ℕ) := (by
    let X := ℕ
    let h_infinite := h23
    exact (inferInstance))
  exact h22

private theorem condition11 : Nonempty TopologyByExample.RadialPlane := by
  have h25 : Nonempty TopologyByExample.RadialPlane := inferInstance
  exact h25

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact12 : ¬(PreconnectedSpace (sp62)) :=
  have _h24 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h26 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact13 : ¬(TopologyByExample.PathPreconnectedSpace (sp62)) :=
  have _h29 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h30 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact14 : ¬(TopologyByExample.ArcConnectedSpace (sp62)) :=
  propLogic0 _ _ fact13 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact15 : LocallyConnectedSpace (sp62) :=
  propLogic138 _ _ _ Shared02.fact199 Shared01.fact926 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact16 : ¬(LocallyPathConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact17 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact18 : ¬(TopologyByExample.BiconnectedSpace (sp62)) :=
  propLogic0 _ _ fact12 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact19 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact933 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact20 : ¬(TopologyByExample.HasDispersionPoint (sp62)) :=
  propLogic12 _ _ _ fact1 fact19 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp62)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact21 : ¬(TopologyByExample.StronglyConnectedSpace (sp62)) :=
  have _h47 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h48 : Nonempty TopologyByExample.RadialPlane := condition11
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact22 : ¬(TotallyDisconnectedSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact23 : ¬(TotallySeparatedSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact24 : ¬(ZeroDimensionalSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact25 : ¬(TopologyByExample.ScatteredSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact26 : ¬(DiscreteTopology (sp62)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact27 : ¬(TopologicalSpace.MetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact28 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp62)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact29 : ¬(TopologyByExample.CountablyMetacompactSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact913 («conditional_rule.sum-countably-metacompact» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact30 : ¬(CompactSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact903 («conditional_rule.sum-compact» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact31 : ¬(ParacompactSpace (sp62)) :=
  propLogic97 _ _ _ Shared01.fact927 («conditional_rule.sum-paracompact» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact32 : T0Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact202 Shared01.fact931
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact33 : T1Space (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact183 Shared01.fact920
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact34 : ¬(T2Space (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact35 : ¬(T25Space (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact36 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact37 : ¬(RegularSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact38 : ¬(CompletelyRegularSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact39 : ¬(NormalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact40 : ¬(CompletelyNormalSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact41 : ¬(PerfectlyNormalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact42 : PreconnectedSpace (sp35) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact189 Shared01.fact912
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact43 : ¬(TopologyByExample.PathPreconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact44 : ¬(TopologyByExample.ArcConnectedSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact45 : LocallyConnectedSpace (sp35) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact199 Shared01.fact926
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact46 : ¬(LocallyPathConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact47 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact48 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp35)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared01.fact933
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact49 : ¬(TopologyByExample.BiconnectedSpace (sp35)) :=
  propLogic12 _ _ _ fact33 fact48 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact50 : ¬(TopologyByExample.HasDispersionPoint (sp35)) :=
  propLogic12 _ _ _ fact33 fact48 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp35)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact51 : ¬(TopologyByExample.StronglyConnectedSpace (sp35)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared01.fact899
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact52 : ¬(TotallyDisconnectedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact53 : ¬(TotallySeparatedSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact54 : ¬(ZeroDimensionalSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact55 : ¬(TopologyByExample.ScatteredSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact56 : ¬(DiscreteTopology (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact57 : ¬(TopologicalSpace.MetrizableSpace (sp35)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact58 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp35)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact59 : ¬(TopologyByExample.CountablyMetacompactSpace (sp35)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared01.fact913
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact60 : ¬(CompactSpace (sp35)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared01.fact903
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact61 : ¬(ParacompactSpace (sp35)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared01.fact922 Shared01.fact927
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.RadialPlane)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact62 : T0Space TopologyByExample.CofiniteWithDiscreteTail :=
  propLogic3 _ _ Shared00.fact211 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact63 : T0Space (sp24) :=
  propLogic178 _ _ fact62 fact62 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact64 : T1Space (sp24) :=
  propLogic178 _ _ Shared00.fact211 Shared00.fact211 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact65 : ¬(T2Space (sp24)) :=
  propLogic179 _ _ Shared00.fact229 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact66 : ¬(T25Space (sp24)) :=
  propLogic179 _ _ Shared00.fact233 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact67 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact220 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact68 : ¬(RegularSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact227 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact69 : ¬(CompletelyRegularSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact216 («conditional_rule.sum-completely-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact70 : ¬(NormalSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact213 («conditional_rule.sum-normal» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact71 : ¬(CompletelyNormalSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact214 («conditional_rule.sum-completely-normal» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact72 : ¬(PerfectlyNormalSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact205 («conditional_rule.sum-perfectly-normal» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

private theorem condition73 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := by
  have h153 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := inferInstance
  exact h153

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact74 : ¬(PreconnectedSpace (sp24)) :=
  have _h154 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h155 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.sum-not-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact75 : ¬(TopologyByExample.PathPreconnectedSpace (sp24)) :=
  have _h158 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h159 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact76 : ¬(TopologyByExample.ArcConnectedSpace (sp24)) :=
  propLogic0 _ _ fact75 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact77 : LocallyConnectedSpace (sp24) :=
  propLogic178 _ _ Shared00.fact224 Shared00.fact224 («conditional_rule.sum-locally-connected» (X
    := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact78 : LocallyPathConnectedSpace (sp24) :=
  propLogic178 _ _ Shared00.fact225 Shared00.fact225 («conditional_rule.sum-locally-path-connected»
    (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact79 : TopologyByExample.LocallyArcConnectedSpace (sp24) :=
  propLogic178 _ _ Shared00.fact197 Shared00.fact197 («conditional_rule.sum-locally-arc-connected»
    (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact80 : ¬(TopologyByExample.BiconnectedSpace (sp24)) :=
  propLogic0 _ _ fact74 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact81 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact231 («conditional_rule.sum-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact82 : ¬(TopologyByExample.HasDispersionPoint (sp24)) :=
  propLogic12 _ _ _ fact64 fact81 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp24)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact83 : ¬(TopologyByExample.StronglyConnectedSpace (sp24)) :=
  have _h176 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h177 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact84 : ¬(TotallyDisconnectedSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact230 («conditional_rule.sum-totally-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact85 : ¬(TotallySeparatedSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact232 («conditional_rule.sum-totally-separated» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact86 : ¬(ZeroDimensionalSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact234 («conditional_rule.sum-zero-dimensional» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact87 : ¬(TopologyByExample.ScatteredSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact228 («conditional_rule.sum-scattered» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact88 : ¬(DiscreteTopology (sp24)) :=
  propLogic179 _ _ Shared00.fact201 («conditional_rule.sum-discrete» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact89 : ¬(TopologicalSpace.MetrizableSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact206 («conditional_rule.sum-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact90 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact207 («conditional_rule.sum-completely-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact91 : ¬(TopologyByExample.CountablyMetacompactSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact198 («conditional_rule.sum-countably-metacompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact92 : ¬(CompactSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact204 («conditional_rule.sum-compact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact93 : ¬(ParacompactSpace (sp24)) :=
  propLogic179 _ _ Shared00.fact226 («conditional_rule.sum-paracompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact94 : T0Space (sp48) :=
  propLogic105 _ _ fact62 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact95 : T1Space (sp48) :=
  propLogic105 _ _ Shared00.fact211 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact96 : ¬(T2Space (sp48)) :=
  propLogic32 _ _ Shared00.fact229 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact97 : ¬(T25Space (sp48)) :=
  propLogic107 _ _ Shared00.fact233 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact98 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp48)) :=
  propLogic107 _ _ Shared00.fact220 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact99 : ¬(RegularSpace (sp48)) :=
  propLogic32 _ _ Shared00.fact227 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact100 : ¬(CompletelyRegularSpace (sp48)) :=
  propLogic107 _ _ Shared00.fact216 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact101 : ¬(NormalSpace (sp48)) :=
  propLogic32 _ _ Shared00.fact213 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact102 : ¬(CompletelyNormalSpace (sp48)) :=
  propLogic32 _ _ Shared00.fact214 («conditional_rule.uniform-cone-completely-normal-reflection» (X
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact103 : ¬(PerfectlyNormalSpace (sp48)) :=
  propLogic13 _ _ Shared00.fact205 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact104 : TopologyByExample.PathPreconnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact105 : PreconnectedSpace (sp48) :=
  propLogic3 _ _ fact104 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact106 : TopologyByExample.ArcConnectedSpace (sp48) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact107 : LocallyConnectedSpace (sp48) :=
  propLogic4 _ _ Shared00.fact224 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact108 : LocallyPathConnectedSpace (sp48) :=
  propLogic18 _ _ Shared00.fact225 («conditional_rule.uniform-cone-locally-path-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact109 : TopologyByExample.LocallyArcConnectedSpace (sp48) :=
  propLogic18 _ _ Shared00.fact197 («conditional_rule.uniform-cone-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact110 : ¬(TopologyByExample.BiconnectedSpace (sp48)) :=
  have _h232 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact111 : ¬(TopologyByExample.HasDispersionPoint (sp48)) :=
  propLogic1 _ _ fact110 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact112 : ¬(TopologyByExample.StronglyConnectedSpace (sp48)) :=
  have _h237 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact113 : ¬(TopologicalSpace.MetrizableSpace (sp48)) :=
  propLogic32 _ _ Shared00.fact206 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact114 : ¬(DiscreteTopology (sp48)) :=
  propLogic0 _ _ fact113 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact115 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp48)) :=
  propLogic10 _ _ _ fact108 fact114 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X :=
    (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact116 : ¬(TotallyDisconnectedSpace (sp48)) :=
  propLogic9 _ _ _ fact105 fact114 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact117 : ¬(TotallySeparatedSpace (sp48)) :=
  propLogic1 _ _ fact96 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp48)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact118 : ¬(ZeroDimensionalSpace (sp48)) :=
  have _h250 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact119 : ¬(TopologyByExample.ScatteredSpace (sp48)) :=
  have _h253 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact120 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp48)) :=
  propLogic32 _ _ Shared00.fact207
    («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact121 : ¬(TopologyByExample.CountablyMetacompactSpace (sp48)) :=
  propLogic107 _ _ Shared00.fact198 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact122 : ¬(CompactSpace (sp48)) :=
  propLogic32 _ _ Shared00.fact204 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact123 : ¬(ParacompactSpace (sp48)) :=
  propLogic13 _ _ Shared00.fact226 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact124 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact125 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared03.fact741 fact62
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact126 : T0Space (sp5) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact302 fact125
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact127 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared03.fact735 Shared00.fact211
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact128 : T1Space (sp5) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact292 fact127
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact129 : ¬(T2Space (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact303 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact130 : ¬(T25Space (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact131 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact132 : ¬(RegularSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact133 : ¬(CompletelyRegularSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact134 : ¬(NormalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact284 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact135 : ¬(CompletelyNormalSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact136 : ¬(PerfectlyNormalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact137 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic109 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared01.fact261 Shared00.fact218
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact138 : PreconnectedSpace (sp5) :=
  propLogic185 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact288 fact137
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact139 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared01.fact240 Shared00.fact217
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact140 : TopologyByExample.PathPreconnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact297 fact139
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact141 : ¬(TopologyByExample.ArcConnectedSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact142 : ¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic149 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact143 : ¬(LocallyConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared01.fact294 fact124 fact142
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact144 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic149 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact145 : ¬(LocallyPathConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared01.fact294 fact124 fact144
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact146 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic149 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact147 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp5)) :=
  propLogic191 _ _ _ _ _ Shared01.fact294 fact124 fact146
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem condition148 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := by
  have h314 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := inferInstance
  exact h314

private theorem fact149 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  have _h315 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := condition148
  propLogic110 _ _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared01.fact261 Shared00.fact218
    Shared01.fact267 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedComb)) (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

private theorem fact150 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic1 _ _ fact149 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem condition151 : Nontrivial TopologyByExample.HewittTelophase := by
  have h318 : Nontrivial TopologyByExample.HewittTelophase := inferInstance
  exact h318

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact152 : ¬(TopologyByExample.BiconnectedSpace (sp5)) :=
  have _h319 : Nontrivial TopologyByExample.HewittTelophase := condition151
  propLogic110 _ _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact288 fact137 fact150
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact153 : ¬(TopologyByExample.HasDispersionPoint (sp5)) :=
  propLogic1 _ _ fact152 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp5)))

private theorem fact154 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared03.fact720 Shared00.fact209
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittCondensedComb)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact155 : TopologyByExample.StronglyConnectedSpace (sp5) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact281 fact154
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact156 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact157 : ¬(TotallyDisconnectedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact158 : ¬(TotallySeparatedSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact159 : ¬(ZeroDimensionalSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact160 : ¬(TopologyByExample.ScatteredSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact161 : ¬(DiscreteTopology (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact162 : ¬(TopologicalSpace.MetrizableSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact163 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact164 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic173 _ _ _ _ _ Shared03.fact737 Shared00.fact222 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittCondensedComb))
    (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact165 : ¬(TopologyByExample.CountablyMetacompactSpace (sp5)) :=
  propLogic192 _ _ _ _ _ Shared01.fact294 fact124 fact164
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact166 : ¬(CompactSpace (sp5)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact278
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact167 : ¬(ParacompactSpace (sp5)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact124 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact168 : T0Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact737 fact62 Shared03.fact741
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact169 : T1Space (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact211 Shared03.fact735
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact170 : ¬(T2Space (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact229
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact171 : ¬(T25Space (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact233
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact172 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact220
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact173 : ¬(RegularSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact227
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact174 : ¬(CompletelyRegularSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact216
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact175 : ¬(NormalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact213
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact176 : ¬(CompletelyNormalSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact214
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact177 : ¬(PerfectlyNormalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact205
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact178 : PreconnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact218 Shared01.fact261
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact179 : TopologyByExample.PathPreconnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact217 Shared01.fact240
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact180 : TopologyByExample.ArcConnectedSpace (sp12) :=
  propLogic70 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact196 Shared01.fact241
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact181 : ¬(LocallyConnectedSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact182 : ¬(LocallyPathConnectedSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact183 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp12)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

private theorem condition184 : Nontrivial TopologyByExample.HewittCondensedComb := by
  have h384 : Nontrivial TopologyByExample.HewittCondensedComb := inferInstance
  exact h384

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact185 : ¬(TopologyByExample.BiconnectedSpace (sp12)) :=
  have _h385 : Nontrivial TopologyByExample.HewittCondensedComb := condition184
  propLogic69 _ _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact218 Shared01.fact261
    Shared00.fact223 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact186 : ¬(TopologyByExample.HasDispersionPoint (sp12)) :=
  propLogic1 _ _ fact185 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp12)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact187 : TopologyByExample.StronglyConnectedSpace (sp12) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact209 Shared03.fact720
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact188 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact231
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact189 : ¬(TotallyDisconnectedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact230
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact190 : ¬(TotallySeparatedSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact232
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact191 : ¬(ZeroDimensionalSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact234
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact192 : ¬(TopologyByExample.ScatteredSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact228
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact193 : ¬(DiscreteTopology (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact201
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact194 : ¬(TopologicalSpace.MetrizableSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact206
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact195 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact207
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact196 : ¬(TopologyByExample.CountablyMetacompactSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact197 : ¬(CompactSpace (sp12)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact204
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact198 : ¬(ParacompactSpace (sp12)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact737 Shared00.fact226
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact199 : T0Space (sp14) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact839 fact62
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact200 : T1Space (sp14) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact799 Shared00.fact211
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact201 : ¬(T2Space (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact229
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact202 : ¬(T25Space (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact233
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact203 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact220
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact204 : ¬(RegularSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact227
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact205 : ¬(CompletelyRegularSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact216
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact206 : ¬(NormalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact213
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact207 : ¬(CompletelyNormalSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact214
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact208 : ¬(PerfectlyNormalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact205
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact209 : PreconnectedSpace (sp14) :=
  propLogic109 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact820 Shared00.fact218
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact210 : ¬(TopologyByExample.PathPreconnectedSpace (sp14)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact211 : ¬(TopologyByExample.ArcConnectedSpace (sp14)) :=
  propLogic111 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact212 : LocallyConnectedSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact826 Shared00.fact224
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact213 : ¬(LocallyPathConnectedSpace (sp14)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact214 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp14)) :=
  propLogic149 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact215 : ¬(TopologyByExample.BiconnectedSpace (sp14)) :=
  have _h446 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := condition148
  propLogic110 _ _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared02.fact820 Shared00.fact218
    Shared01.fact486 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.KirchSpace)) (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact216 : ¬(TopologyByExample.HasDispersionPoint (sp14)) :=
  propLogic1 _ _ fact215 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp14)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact217 : TopologyByExample.StronglyConnectedSpace (sp14) :=
  propLogic113 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared01.fact494 Shared00.fact209
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact218 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact231
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact219 : ¬(TotallyDisconnectedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact230
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact220 : ¬(TotallySeparatedSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact232
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact221 : ¬(ZeroDimensionalSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact234
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact222 : ¬(TopologyByExample.ScatteredSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact228
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact223 : ¬(DiscreteTopology (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact201
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact224 : ¬(TopologicalSpace.MetrizableSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact206
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact225 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact207
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact226 : ¬(TopologyByExample.CountablyMetacompactSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact227 : ¬(CompactSpace (sp14)) :=
  propLogic173 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact204
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact228 : ¬(ParacompactSpace (sp14)) :=
  propLogic112 _ _ _ _ _ Shared01.fact485 Shared00.fact222 Shared00.fact226
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact229 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail))
    :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact230 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail))
    :=
  propLogic113 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact219 fact62
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact231 : T0Space (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact302 fact230
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact232 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail))
    :=
  propLogic113 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact209 Shared00.fact211
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact233 : T1Space (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact292 fact232
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact234 : ¬(T2Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact303 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact235 : ¬(T25Space (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact306
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact236 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact237 : ¬(RegularSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact299
    («conditional_rule.wedge-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact238 : ¬(CompletelyRegularSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact239 : ¬(NormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact284 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact240 : ¬(CompletelyNormalSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact241 : ¬(PerfectlyNormalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact242 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail))
    :=
  propLogic109 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact203 Shared00.fact218
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittCondensedBernsteinCone)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact243 : PreconnectedSpace (sp1) :=
  propLogic185 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact288 fact242
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact244 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact188 Shared00.fact217
    («conditional_rule.wedge-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact245 : TopologyByExample.PathPreconnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact297 fact244
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact246 : ¬(TopologyByExample.ArcConnectedSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact247 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail))
    :=
  propLogic113 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact197 Shared00.fact224
    («conditional_rule.wedge-locally-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact248 : LocallyConnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact296 fact247
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact249 : ¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail)))
    :=
  propLogic149 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact250 : ¬(LocallyPathConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact294 fact229 fact249
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact251 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic149 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact252 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp1)) :=
  propLogic191 _ _ _ _ _ Shared01.fact294 fact229 fact251
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact253 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.CofiniteWithDiscreteTail)))
    :=
  have _h525 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := condition148
  propLogic110 _ _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact203 Shared00.fact218
    Shared03.fact212 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

private theorem fact254 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic1 _ _ fact253 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact255 : ¬(TopologyByExample.BiconnectedSpace (sp1)) :=
  have _h528 : Nontrivial TopologyByExample.HewittTelophase := condition151
  propLogic110 _ _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact288 fact242 fact254
    («conditional_rule.wedge-not-biconnected-right» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact256 : ¬(TopologyByExample.HasDispersionPoint (sp1)) :=
  propLogic1 _ _ fact255 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp1)))

private theorem fact257 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared03.fact191 Shared00.fact209
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact258 : TopologyByExample.StronglyConnectedSpace (sp1) :=
  propLogic184 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact281 fact257
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact259 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.HewittTelophase))
    (Y := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact260 : ¬(TotallyDisconnectedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact261 : ¬(TotallySeparatedSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact262 : ¬(ZeroDimensionalSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact263 : ¬(TopologyByExample.ScatteredSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact264 : ¬(DiscreteTopology (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact265 : ¬(TopologicalSpace.MetrizableSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact266 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

private theorem fact267 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic173 _ _ _ _ _ Shared03.fact211 Shared00.fact222 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittCondensedBernsteinCone)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact268 : ¬(TopologyByExample.CountablyMetacompactSpace (sp1)) :=
  propLogic192 _ _ _ _ _ Shared01.fact294 fact229 fact267
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact269 : ¬(CompactSpace (sp1)) :=
  propLogic187 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact278
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact270 : ¬(ParacompactSpace (sp1)) :=
  propLogic186 _ _ _ _ _ Shared01.fact294 fact229 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact271 : T0Space (sp8) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact211 fact62 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact272 : T1Space (sp8) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact211 Shared03.fact209
    («conditional_rule.wedge-t1» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact273 : ¬(T2Space (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact229
    («conditional_rule.wedge-t2» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact274 : ¬(T25Space (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact233
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact275 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact220
    («conditional_rule.wedge-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact276 : ¬(RegularSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact227
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact277 : ¬(CompletelyRegularSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact216
    («conditional_rule.wedge-completely-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact278 : ¬(NormalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact213
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact279 : ¬(CompletelyNormalSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact214
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact280 : ¬(PerfectlyNormalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact205
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact281 : PreconnectedSpace (sp8) :=
  propLogic70 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact218 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact282 : TopologyByExample.PathPreconnectedSpace (sp8) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact217 Shared03.fact188
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact283 : TopologyByExample.ArcConnectedSpace (sp8) :=
  propLogic70 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact196 Shared03.fact189
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact284 : LocallyConnectedSpace (sp8) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact224 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact285 : ¬(LocallyPathConnectedSpace (sp8)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact286 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp8)) :=
  propLogic74 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

private theorem condition287 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := by
  have h593 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := inferInstance
  exact h593

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact288 : ¬(TopologyByExample.BiconnectedSpace (sp8)) :=
  have _h594 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition287
  propLogic69 _ _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact218 Shared03.fact203
    Shared00.fact223 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact289 : ¬(TopologyByExample.HasDispersionPoint (sp8)) :=
  propLogic1 _ _ fact288 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp8)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact290 : TopologyByExample.StronglyConnectedSpace (sp8) :=
  propLogic72 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact209 Shared03.fact191
    («conditional_rule.wedge-strongly-connected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact291 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact231
    («conditional_rule.wedge-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact292 : ¬(TotallyDisconnectedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact230
    («conditional_rule.wedge-totally-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact293 : ¬(TotallySeparatedSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact232
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact294 : ¬(ZeroDimensionalSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact234
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.CofiniteWithDiscreteTail))
    (Y := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact295 : ¬(TopologyByExample.ScatteredSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact228
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact296 : ¬(DiscreteTopology (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact201
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact297 : ¬(TopologicalSpace.MetrizableSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact206
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact298 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact207
    («conditional_rule.wedge-completely-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact299 : ¬(TopologyByExample.CountablyMetacompactSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact300 : ¬(CompactSpace (sp8)) :=
  propLogic114 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact204
    («conditional_rule.wedge-compact» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact301 : ¬(ParacompactSpace (sp8)) :=
  propLogic73 _ _ _ _ _ Shared00.fact222 Shared03.fact211 Shared00.fact226
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

private theorem fact302 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

private theorem fact303 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact291 fact62
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact304 : T0Space (sp3) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact294 fact303 Shared01.fact302
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact305 : T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact271 Shared00.fact211
    («conditional_rule.wedge-t1» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact306 : T1Space (sp3) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact294 fact305 Shared01.fact292
    («conditional_rule.wedge-t1» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact307 : ¬(T2Space (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact303 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact308 : ¬(T25Space (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact306 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact309 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact291
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact310 : ¬(RegularSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact299 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact311 : ¬(CompletelyRegularSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact287
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact312 : ¬(NormalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact284 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact313 : ¬(CompletelyNormalSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact285
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact314 : ¬(PerfectlyNormalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact298
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact315 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic109 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact280 Shared00.fact218
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact316 : PreconnectedSpace (sp3) :=
  propLogic70 _ _ _ _ _ fact302 Shared01.fact294 fact315 Shared01.fact288
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact317 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact289 Shared00.fact217
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact318 : TopologyByExample.PathPreconnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact294 fact317 Shared01.fact297
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact319 : ¬(TopologyByExample.ArcConnectedSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact320 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact288 Shared00.fact224
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact321 : LocallyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact294 fact320 Shared01.fact296
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact322 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact285 Shared00.fact225
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact323 : LocallyPathConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact294 fact322 Shared01.fact295
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact324 : ¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic149 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact277
    («conditional_rule.wedge-locally-arc-connected» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact325 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp3)) :=
  propLogic73 _ _ _ _ _ fact302 Shared01.fact294 fact324
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact326 : ¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  have _h673 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := condition148
  propLogic110 _ _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact280 Shared00.fact218
    Shared03.fact287 («conditional_rule.wedge-not-biconnected-left» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

private theorem fact327 : ¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic1 _ _ fact326 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact328 : ¬(TopologyByExample.BiconnectedSpace (sp3)) :=
  have _h676 : Nontrivial TopologyByExample.HewittTelophase := condition151
  propLogic69 _ _ _ _ _ _ fact302 Shared01.fact294 fact315 Shared01.fact288 fact327
    («conditional_rule.wedge-not-biconnected-left» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact329 : ¬(TopologyByExample.HasDispersionPoint (sp3)) :=
  propLogic1 _ _ fact328 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp3)))

private theorem fact330 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact270 Shared00.fact209
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittStarDoubledCircle))
    (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact331 : TopologyByExample.StronglyConnectedSpace (sp3) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact294 fact330 Shared01.fact281
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact332 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact304
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact333 : ¬(TotallyDisconnectedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact300
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact334 : ¬(TotallySeparatedSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact305
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact335 : ¬(ZeroDimensionalSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact307
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact336 : ¬(TopologyByExample.ScatteredSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact301
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact337 : ¬(DiscreteTopology (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact289
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact338 : ¬(TopologicalSpace.MetrizableSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact279
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact339 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact280
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

private theorem fact340 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact341 : ¬(TopologyByExample.CountablyMetacompactSpace (sp3)) :=
  propLogic114 _ _ _ _ _ fact302 Shared01.fact294 fact340
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact342 : ¬(CompactSpace (sp3)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact278 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact343 : ¬(ParacompactSpace (sp3)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact294 Shared01.fact277
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.HewittTelophase)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact344 : T0Space (sp2) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact757 fact303 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact345 : ¬(T1Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact346 : ¬(T2Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact765 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact347 : ¬(T25Space (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact769 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact348 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact349 : ¬(RegularSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact738 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact350 : ¬(CompletelyRegularSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact351 : ¬(NormalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact352 : ¬(CompletelyNormalSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact353 : ¬(PerfectlyNormalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact354 : PreconnectedSpace (sp2) :=
  propLogic70 _ _ _ _ _ fact302 Shared01.fact757 fact315 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact355 : TopologyByExample.PathPreconnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact757 fact317 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

private theorem fact356 : TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic109 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared03.fact264 Shared00.fact196
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact357 : TopologyByExample.ArcConnectedSpace (sp2) :=
  propLogic70 _ _ _ _ _ fact302 Shared01.fact757 fact356 Shared01.fact729
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact358 : LocallyConnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact757 fact320 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact359 : LocallyPathConnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact757 fact322 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact360 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact302 Shared01.fact757 fact324
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact361 : ¬(DiscreteTopology (sp2)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

private theorem fact362 : ¬(Subsingleton (sp2)) :=
  propLogic1 _ _ fact361 (fun _ ↦ «conditional_rule.subsingleton-implies-discrete» (X := (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact363 : ¬(TopologyByExample.BiconnectedSpace (sp2)) :=
  propLogic66 _ _ _ fact357 fact362 (fun _ _ ↦
    «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X := (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact364 : ¬(TopologyByExample.HasDispersionPoint (sp2)) :=
  propLogic1 _ _ fact363 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp2)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact365 : TopologyByExample.StronglyConnectedSpace (sp2) :=
  propLogic72 _ _ _ _ _ fact302 Shared01.fact757 fact330 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact366 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact367 : ¬(TotallyDisconnectedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact368 : ¬(TotallySeparatedSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact369 : ¬(ZeroDimensionalSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact370 : ¬(TopologyByExample.ScatteredSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact371 : ¬(TopologicalSpace.MetrizableSpace (sp2)) :=
  propLogic74 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact372 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp2)) :=
  propLogic71 _ _ _ _ _ fact302 Shared01.fact757 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact373 : ¬(TopologyByExample.CountablyMetacompactSpace (sp2)) :=
  propLogic114 _ _ _ _ _ fact302 Shared01.fact757 fact340
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) (Y
    := (TopologyByExample.OverlappingInterval)))

private theorem fact374 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic173 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared00.fact204
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact375 : ¬(CompactSpace (sp2)) :=
  propLogic114 _ _ _ _ _ fact302 Shared01.fact757 fact374 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

private theorem fact376 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic112 _ _ _ _ _ Shared03.fact273 Shared00.fact222 Shared00.fact226
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittStarDoubledCircle)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact377 : ¬(ParacompactSpace (sp2)) :=
  propLogic73 _ _ _ _ _ fact302 Shared01.fact757 fact376 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact378 : TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.HewittTelophase)) (Y := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact379 : ¬(T0Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact694 («conditional_rule.wedge-t0» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact380 : ¬(T1Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact695 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact381 : ¬(T2Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact696 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact382 : ¬(T25Space (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact700 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact383 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact678
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact384 : ¬(RegularSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact690 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact385 : ¬(CompletelyRegularSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact673
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact386 : ¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic112 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared00.fact213
    («conditional_rule.wedge-normal» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact387 : ¬(NormalSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact378 Shared01.fact679 fact386 («conditional_rule.wedge-normal» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact388 : ¬(CompletelyNormalSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact672
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact389 : ¬(PerfectlyNormalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact689
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact390 : PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic109 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact288 Shared00.fact218
    («conditional_rule.wedge-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact391 : PreconnectedSpace (sp0) :=
  propLogic70 _ _ _ _ _ fact378 Shared01.fact679 fact390 Shared01.fact674
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact392 : TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact297 Shared00.fact217
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact393 : TopologyByExample.PathPreconnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact679 fact392 Shared01.fact688
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact394 : ¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic111 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact276
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact395 : ¬(TopologyByExample.ArcConnectedSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact378 Shared01.fact679 fact394 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

private theorem fact396 : LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact296 Shared00.fact224
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact397 : LocallyConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact679 fact396 Shared01.fact683
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact398 : LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact295 Shared00.fact225
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact399 : LocallyPathConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact679 fact398 Shared01.fact684
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact400 : TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact282 Shared00.fact197
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact401 : TopologyByExample.LocallyArcConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact679 fact400 Shared01.fact682
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact402 : ¬(TopologyByExample.BiconnectedSpace (sp0)) :=
  propLogic196 _ _ _ fact379 fact388 (fun _ h2 ↦
    «conditional_rule.biconnected-not-t0-implies-completely-normal» (X := (sp0)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact403 : ¬(TopologyByExample.HasDispersionPoint (sp0)) :=
  propLogic1 _ _ fact402 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp0)))

private theorem fact404 : TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact281 Shared00.fact209
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact405 : TopologyByExample.StronglyConnectedSpace (sp0) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact679 fact404 Shared01.fact693
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact406 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact698
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact407 : ¬(TotallyDisconnectedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact697
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact408 : ¬(TotallySeparatedSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact699
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact409 : ¬(ZeroDimensionalSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact701
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact410 : ¬(TopologyByExample.ScatteredSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact692
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact411 : ¬(DiscreteTopology (sp0)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact677
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact412 : ¬(TopologicalSpace.MetrizableSpace (sp0)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact685
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact413 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp0)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact679 Shared01.fact668
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact414 : ¬(TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic173 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared00.fact198
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.HewittTelophase)) (Y
    := (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact415 : ¬(TopologyByExample.CountablyMetacompactSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact378 Shared01.fact679 fact414
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))

private theorem fact416 : ¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic173 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared00.fact204
    («conditional_rule.wedge-compact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact417 : ¬(CompactSpace (sp0)) :=
  propLogic114 _ _ _ _ _ fact378 Shared01.fact679 fact416 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

private theorem fact418 : ¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) :=
  propLogic112 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared00.fact226
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact419 : ¬(ParacompactSpace (sp0)) :=
  propLogic73 _ _ _ _ _ fact378 Shared01.fact679 fact418 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))

private theorem fact420 : T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail)) :=
  propLogic113 _ _ _ _ _ Shared01.fact294 Shared00.fact222 Shared01.fact302 fact62
    («conditional_rule.wedge-t0» (X := (TopologyByExample.HewittTelophase)) (Y :=
    (TopologyByExample.CofiniteWithDiscreteTail)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact421 : T0Space (sp4) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact757 fact420 Shared01.fact755
    («conditional_rule.wedge-t0» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact422 : ¬(T1Space (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact764 («conditional_rule.wedge-t1» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact423 : ¬(T2Space (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact765 («conditional_rule.wedge-t2» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact424 : ¬(T25Space (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact769 («conditional_rule.wedge-urysohn»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact425 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact754
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact426 : ¬(RegularSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact738 («conditional_rule.wedge-regular»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact427 : ¬(CompletelyRegularSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact745
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact428 : ¬(NormalSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact761 («conditional_rule.wedge-normal»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact429 : ¬(CompletelyNormalSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact744
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact430 : ¬(PerfectlyNormalSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact763
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact431 : PreconnectedSpace (sp4) :=
  propLogic70 _ _ _ _ _ fact378 Shared01.fact757 fact390 Shared01.fact747
    («conditional_rule.wedge-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact432 : TopologyByExample.PathPreconnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact757 fact392 Shared01.fact746
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact433 : ¬(TopologyByExample.ArcConnectedSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact378 Shared01.fact757 fact394 («conditional_rule.wedge-arc-connected»
    (X := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact434 : LocallyConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact757 fact396 Shared01.fact759
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact435 : LocallyPathConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact757 fact398 Shared01.fact760
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact436 : TopologyByExample.LocallyArcConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact757 fact400 Shared01.fact730
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact437 : ¬(DiscreteTopology (sp4)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact734
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact438 : ¬(TopologyByExample.BiconnectedSpace (sp4)) :=
  propLogic38 _ _ _ fact436 fact437 (fun _ _ ↦
    «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X := (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact439 : ¬(TopologyByExample.HasDispersionPoint (sp4)) :=
  propLogic1 _ _ fact438 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp4)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact440 : TopologyByExample.StronglyConnectedSpace (sp4) :=
  propLogic72 _ _ _ _ _ fact378 Shared01.fact757 fact404 Shared01.fact752
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact441 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact767
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact442 : ¬(TotallyDisconnectedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact766
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact443 : ¬(TotallySeparatedSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact768
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact444 : ¬(ZeroDimensionalSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact770
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact445 : ¬(TopologyByExample.ScatteredSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact733
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact446 : ¬(TopologicalSpace.MetrizableSpace (sp4)) :=
  propLogic74 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact739
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact447 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp4)) :=
  propLogic71 _ _ _ _ _ fact378 Shared01.fact757 Shared01.fact740
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact448 : ¬(TopologyByExample.CountablyMetacompactSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact378 Shared01.fact757 fact414
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.CofiniteWithDiscreteTail))) (Y :=
    (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact449 : ¬(CompactSpace (sp4)) :=
  propLogic114 _ _ _ _ _ fact378 Shared01.fact757 fact416 («conditional_rule.wedge-compact» (X :=
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact450 : ¬(ParacompactSpace (sp4)) :=
  propLogic73 _ _ _ _ _ fact378 Shared01.fact757 fact418 («conditional_rule.wedge-paracompact» (X
    := (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.CofiniteWithDiscreteTail))) (Y := (TopologyByExample.OverlappingInterval)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition451 : Nonempty (WithTopology Bool ⊤) := by
  have h925 : Nontrivial (WithTopology Bool ⊤) := inferInstance
  let : Nontrivial (WithTopology Bool ⊤) := h925
  have h924 : Nonempty (WithTopology Bool ⊤) := (by
    let X := WithTopology Bool ⊤
    let h_nontrivial := h925
    exact (inferInstance))
  exact h924

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact452 : ¬(T0Space (sp51)) :=
  have _h923 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h926 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact598 («conditional_rule.product-t0» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact453 : ¬(T1Space (sp51)) :=
  have _h929 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h930 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic97 _ _ _ Shared03.fact653 («conditional_rule.product-t1» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact454 : ¬(T2Space (sp51)) :=
  have _h933 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h934 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact229 («conditional_rule.product-t2» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact455 : ¬(T25Space (sp51)) :=
  have _h937 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h938 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact233 («conditional_rule.product-urysohn» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact456 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp51)) :=
  have _h941 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h942 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact220 («conditional_rule.product-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact457 : ¬(RegularSpace (sp51)) :=
  have _h945 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h946 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact227 («conditional_rule.product-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact458 : ¬(CompletelyRegularSpace (sp51)) :=
  have _h949 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h950 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact216 («conditional_rule.product-completely-regular» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact459 : ¬(NormalSpace (sp51)) :=
  have _h953 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared00.fact213 («conditional_rule.product-normal-first-factor» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact460 : ¬(CompletelyNormalSpace (sp51)) :=
  have _h956 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared00.fact214 («conditional_rule.product-completely-normal-first-factor» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact461 : ¬(PerfectlyNormalSpace (sp51)) :=
  have _h959 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared00.fact205 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact462 : PreconnectedSpace (sp51) :=
  propLogic5 _ _ _ Shared00.fact218 Shared03.fact615 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact463 : TopologyByExample.PathPreconnectedSpace (sp51) :=
  propLogic5 _ _ _ Shared00.fact217 Shared03.fact634 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact464 : TopologyByExample.ArcConnectedSpace (sp51) :=
  propLogic130 _ _ _ _ Shared03.fact695 Shared00.fact196 Shared00.fact231
    («conditional_rule.product-arc-connected-ultraconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact465 : LocallyConnectedSpace (sp51) :=
  propLogic5 _ _ _ Shared00.fact224 Shared03.fact631 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact466 : LocallyPathConnectedSpace (sp51) :=
  propLogic5 _ _ _ Shared00.fact225 Shared03.fact630 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact467 : TopologyByExample.LocallyArcConnectedSpace (sp51) :=
  have _h972 : Nontrivial TopologyByExample.CofiniteWithDiscreteTail := condition148
  propLogic131 _ _ _ _ Shared00.fact196 Shared00.fact197 Shared03.fact596
    («conditional_rule.product-locally-arc-connected-indiscrete» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact468 : ¬(TopologyByExample.BiconnectedSpace (sp51)) :=
  propLogic167 _ _ _ Shared00.fact219 Shared03.fact597
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact469 : ¬(TopologyByExample.HasDispersionPoint (sp51)) :=
  propLogic1 _ _ fact468 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp51)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact470 : TopologyByExample.StronglyConnectedSpace (sp51) :=
  propLogic5 _ _ _ Shared00.fact209 Shared03.fact624 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact471 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp51)) :=
  have _h981 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h982 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact231 («conditional_rule.product-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact472 : ¬(TotallyDisconnectedSpace (sp51)) :=
  have _h985 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h986 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact230 («conditional_rule.product-totally-disconnected» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact473 : ¬(TotallySeparatedSpace (sp51)) :=
  have _h989 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h990 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact232 («conditional_rule.product-totally-separated» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact474 : ¬(ZeroDimensionalSpace (sp51)) :=
  have _h993 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h994 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact234 («conditional_rule.product-zero-dimensional» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact475 : ¬(TopologyByExample.ScatteredSpace (sp51)) :=
  have _h997 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h998 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact228 («conditional_rule.product-scattered» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact476 : ¬(DiscreteTopology (sp51)) :=
  have _h1001 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared00.fact201 («conditional_rule.product-discrete-first-factor» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact477 : ¬(TopologicalSpace.MetrizableSpace (sp51)) :=
  have _h1004 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h1005 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact206 («conditional_rule.product-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact478 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp51)) :=
  have _h1008 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h1009 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact207 («conditional_rule.product-completely-metrizable» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact479 : ¬(TopologyByExample.CountablyMetacompactSpace (sp51)) :=
  have _h1012 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared00.fact198 («conditional_rule.product-countably-metacompact-first-factor»
    (X := (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact480 : ¬(CompactSpace (sp51)) :=
  have _h1015 : Nonempty TopologyByExample.CofiniteWithDiscreteTail := condition73
  have _h1016 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic100 _ _ _ Shared00.fact204 («conditional_rule.product-compact» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact481 : ¬(ParacompactSpace (sp51)) :=
  have _h1019 : Nonempty (WithTopology Bool ⊤) := condition451
  propLogic28 _ _ Shared00.fact226 («conditional_rule.product-paracompact-first-factor» (X :=
    (TopologyByExample.CofiniteWithDiscreteTail)) (Y := (WithTopology Bool ⊤)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact482 : T0Space (sp69) :=
  propLogic5 _ _ _ Shared01.fact103 Shared01.fact957 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℝ)) (Y := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition483 : Nonempty (CofiniteTopology ℝ) := by
  have h1025 : 𝔠 ≤ #ℝ := TopologyByExample.CofiniteReal.continuum_le
  have h1026 : Uncountable ℝ := (by
    let X := ℝ
    let h_continuum := h1025
    exact (TopologyByExample.CofiniteTopology.uncountable_of_continuum_le h_continuum))
  let : Uncountable ℝ := h1026
  have h1027 : Infinite ℝ := (by
    let X := ℝ
    let h_continuum := h1025
    let h_uncountable := h1026
    exact (inferInstance))
  let : Infinite ℝ := h1027
  have h1024 : Nonempty (CofiniteTopology ℝ) := (by
    let X := ℝ
    let h_continuum := h1025
    let h_uncountable := h1026
    let h_infinite := h1027
    exact (inferInstance))
  exact h1024

private theorem condition484 : Nonempty (Topology.WithUpper ℝ) := by
  have h1030 : Nontrivial ℝ := inferInstance
  let : Nontrivial ℝ := h1030
  have h1031 : Nonempty ℝ := (by
    let X := ℝ
    let h_nontrivial := h1030
    exact (inferInstance))
  let : Nonempty ℝ := h1031
  have h1029 : Nonempty (Topology.WithUpper ℝ) := (by
    let X := ℝ
    let h_nontrivial := h1030
    let h_nonempty := h1031
    exact (inferInstance))
  exact h1029

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact485 : ¬(T1Space (sp69)) :=
  have _h1028 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1032 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic97 _ _ _ Shared01.fact958 («conditional_rule.product-t1» (X := (CofiniteTopology ℝ)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact486 : ¬(T2Space (sp69)) :=
  have _h1035 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1036 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact90 («conditional_rule.product-t2» (X := (CofiniteTopology ℝ)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact487 : ¬(T25Space (sp69)) :=
  have _h1039 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1040 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact104 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact488 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp69)) :=
  have _h1043 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1044 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact112 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact489 : ¬(RegularSpace (sp69)) :=
  have _h1047 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1048 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact105 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact490 : ¬(CompletelyRegularSpace (sp69)) :=
  have _h1051 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1052 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact106 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact491 : ¬(NormalSpace (sp69)) :=
  have _h1055 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic28 _ _ Shared01.fact101 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact492 : ¬(CompletelyNormalSpace (sp69)) :=
  have _h1058 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic28 _ _ Shared01.fact102 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact493 : ¬(PerfectlyNormalSpace (sp69)) :=
  have _h1061 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic28 _ _ Shared01.fact121 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact494 : PreconnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact107 Shared01.fact943 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact495 : TopologyByExample.PathPreconnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact120 Shared01.fact942 (fun _ _ ↦
    «conditional_rule.product-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact496 : TopologyByExample.ArcConnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact87 Shared01.fact936 (fun _ _ ↦
    «conditional_rule.product-arc-connected» (X := (CofiniteTopology ℝ)) (Y := (Topology.WithUpper
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact497 : LocallyConnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact117 Shared01.fact952 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact498 : LocallyPathConnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact118 Shared01.fact951 (fun _ _ ↦
    «conditional_rule.product-locally-path-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact499 : TopologyByExample.LocallyArcConnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact116 Shared01.fact950 (fun _ _ ↦
    «conditional_rule.product-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact500 : ¬(TopologyByExample.BiconnectedSpace (sp69)) :=
  propLogic167 _ _ _ Shared01.fact122 Shared01.fact956
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℝ)) (Y
    := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact501 : ¬(TopologyByExample.HasDispersionPoint (sp69)) :=
  propLogic1 _ _ fact500 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp69)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact502 : TopologyByExample.StronglyConnectedSpace (sp69) :=
  propLogic5 _ _ _ Shared01.fact94 Shared01.fact955 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℝ)) (Y :=
    (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact503 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp69)) :=
  have _h1082 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1083 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact125 («conditional_rule.product-totally-path-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact504 : ¬(TotallyDisconnectedSpace (sp69)) :=
  have _h1086 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1087 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact124 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact505 : ¬(TotallySeparatedSpace (sp69)) :=
  have _h1090 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1091 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact126 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact506 : ¬(ZeroDimensionalSpace (sp69)) :=
  have _h1094 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1095 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact127 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact507 : ¬(TopologyByExample.ScatteredSpace (sp69)) :=
  have _h1098 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1099 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact123 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact508 : ¬(DiscreteTopology (sp69)) :=
  have _h1102 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic28 _ _ Shared01.fact111 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact509 : ¬(TopologicalSpace.MetrizableSpace (sp69)) :=
  have _h1105 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1106 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact91 («conditional_rule.product-metrizable» (X := (CofiniteTopology
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact510 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp69)) :=
  have _h1109 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1110 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic100 _ _ _ Shared01.fact92 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact511 : ¬(TopologyByExample.CountablyMetacompactSpace (sp69)) :=
  have _h1113 : Nonempty (CofiniteTopology ℝ) := condition483
  propLogic28 _ _ Shared01.fact944 («conditional_rule.product-countably-metacompact-second-factor»
    (X := (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact512 : ¬(CompactSpace (sp69)) :=
  have _h1116 : Nonempty (CofiniteTopology ℝ) := condition483
  have _h1117 : Nonempty (Topology.WithUpper ℝ) := condition484
  propLogic97 _ _ _ Shared01.fact938 («conditional_rule.product-compact» (X := (CofiniteTopology
    ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact513 : ¬(ParacompactSpace (sp69)) :=
  have _h1120 : Nonempty (CofiniteTopology ℝ) := condition483
  propLogic28 _ _ Shared01.fact954 («conditional_rule.product-paracompact-second-factor» (X :=
    (CofiniteTopology ℝ)) (Y := (Topology.WithUpper ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact514 : T0Space (sp22) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact103 Shared03.fact741
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact515 : T1Space (sp22) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact95 Shared03.fact735
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact516 : ¬(T2Space (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact90
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact517 : ¬(T25Space (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact518 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact519 : ¬(RegularSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact520 : ¬(CompletelyRegularSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact521 : ¬(NormalSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact101
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact522 : ¬(CompletelyNormalSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact523 : ¬(PerfectlyNormalSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact524 : PreconnectedSpace (sp22) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact107 Shared01.fact261
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact525 : TopologyByExample.PathPreconnectedSpace (sp22) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact120 Shared01.fact240
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact526 : TopologyByExample.ArcConnectedSpace (sp22) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact87 Shared01.fact241
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact527 : ¬(LocallyConnectedSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared03.fact723
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact528 : ¬(LocallyPathConnectedSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared03.fact724
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact529 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact268
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact530 : ¬(TopologyByExample.BiconnectedSpace (sp22)) :=
  have _h1155 : Nontrivial TopologyByExample.HewittCondensedComb := condition184
  propLogic69 _ _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact107 Shared01.fact261
    Shared01.fact115 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact531 : ¬(TopologyByExample.HasDispersionPoint (sp22)) :=
  propLogic1 _ _ fact530 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp22)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact532 : TopologyByExample.StronglyConnectedSpace (sp22) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact94 Shared03.fact720
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact533 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact534 : ¬(TotallyDisconnectedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact535 : ¬(TotallySeparatedSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact536 : ¬(ZeroDimensionalSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact537 : ¬(TopologyByExample.ScatteredSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact538 : ¬(DiscreteTopology (sp22)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact539 : ¬(TopologicalSpace.MetrizableSpace (sp22)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact540 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp22)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact541 : TopologyByExample.CountablyMetacompactSpace (sp22) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact110 Shared01.fact262
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact542 : ¬(CompactSpace (sp22)) :=
  propLogic122 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact250
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact543 : ¬(ParacompactSpace (sp22)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact737 Shared01.fact269
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedComb)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact544 : T0Space (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared02.fact839 Shared01.fact103
    («conditional_rule.wedge-t0» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact545 : T1Space (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared02.fact799 Shared01.fact95
    («conditional_rule.wedge-t1» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact546 : ¬(T2Space (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact90
    («conditional_rule.wedge-t2» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact547 : ¬(T25Space (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact548 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact549 : ¬(RegularSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact550 : ¬(CompletelyRegularSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact551 : ¬(NormalSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact101
    («conditional_rule.wedge-normal» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact552 : ¬(CompletelyNormalSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact553 : ¬(PerfectlyNormalSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact554 : PreconnectedSpace (sp36) :=
  propLogic185 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared02.fact820 Shared01.fact107
    («conditional_rule.wedge-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact555 : ¬(TopologyByExample.PathPreconnectedSpace (sp36)) :=
  propLogic186 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact491
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact556 : ¬(TopologyByExample.ArcConnectedSpace (sp36)) :=
  propLogic187 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact462
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact557 : LocallyConnectedSpace (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared02.fact826 Shared01.fact117
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact558 : ¬(LocallyPathConnectedSpace (sp36)) :=
  propLogic186 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared02.fact828
    («conditional_rule.wedge-locally-path-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact559 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp36)) :=
  propLogic186 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared02.fact824
    («conditional_rule.wedge-locally-arc-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact560 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact561 : ¬(TopologyByExample.BiconnectedSpace (sp36)) :=
  propLogic12 _ _ _ fact545 fact560 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact562 : ¬(TopologyByExample.HasDispersionPoint (sp36)) :=
  propLogic12 _ _ _ fact545 fact560 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp36)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact563 : TopologyByExample.StronglyConnectedSpace (sp36) :=
  propLogic184 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact494 Shared01.fact94
    («conditional_rule.wedge-strongly-connected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact564 : ¬(TotallyDisconnectedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact565 : ¬(TotallySeparatedSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact566 : ¬(ZeroDimensionalSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact567 : ¬(TopologyByExample.ScatteredSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact568 : ¬(DiscreteTopology (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact569 : ¬(TopologicalSpace.MetrizableSpace (sp36)) :=
  propLogic191 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact570 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp36)) :=
  propLogic192 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact571 : TopologyByExample.CountablyMetacompactSpace (sp36) :=
  propLogic185 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact481 Shared01.fact110
    («conditional_rule.wedge-countably-metacompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact572 : ¬(CompactSpace (sp36)) :=
  propLogic187 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact471
    («conditional_rule.wedge-compact» (X := (TopologyByExample.KirchSpace)) (Y := (CofiniteTopology
    ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact573 : ¬(ParacompactSpace (sp36)) :=
  propLogic186 _ _ _ _ _ Shared01.fact485 Shared01.fact114 Shared01.fact490
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.KirchSpace)) (Y :=
    (CofiniteTopology ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact574 : T0Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact103 Shared03.fact219
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact575 : T1Space (sp19) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact95 Shared03.fact209
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact576 : ¬(T2Space (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact90
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact577 : ¬(T25Space (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact104
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact578 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact112
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact579 : ¬(RegularSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact105
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact580 : ¬(CompletelyRegularSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact106
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact581 : ¬(NormalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact101
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact582 : ¬(CompletelyNormalSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact102
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact583 : ¬(PerfectlyNormalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact121
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact584 : PreconnectedSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact107 Shared03.fact203
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact585 : TopologyByExample.PathPreconnectedSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact120 Shared03.fact188
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact586 : TopologyByExample.ArcConnectedSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact87 Shared03.fact189
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact587 : LocallyConnectedSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact117 Shared03.fact197
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact588 : ¬(LocallyPathConnectedSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared03.fact192
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact589 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared03.fact213
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact590 : ¬(TopologyByExample.BiconnectedSpace (sp19)) :=
  have _h1276 : Nontrivial TopologyByExample.HewittCondensedBernsteinCone := condition287
  propLogic69 _ _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact107 Shared03.fact203
    Shared01.fact115 («conditional_rule.wedge-not-biconnected-left» (X := (CofiniteTopology ℝ)) (Y
    := (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact591 : ¬(TopologyByExample.HasDispersionPoint (sp19)) :=
  propLogic1 _ _ fact590 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp19)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact592 : TopologyByExample.StronglyConnectedSpace (sp19) :=
  propLogic123 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact94 Shared03.fact191
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact593 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact125
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact594 : ¬(TotallyDisconnectedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact124
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact595 : ¬(TotallySeparatedSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact126
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact596 : ¬(ZeroDimensionalSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact127
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact597 : ¬(TopologyByExample.ScatteredSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact123
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact598 : ¬(DiscreteTopology (sp19)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact111
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact599 : ¬(TopologicalSpace.MetrizableSpace (sp19)) :=
  propLogic124 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact91
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact600 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp19)) :=
  propLogic150 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact92
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact601 : TopologyByExample.CountablyMetacompactSpace (sp19) :=
  propLogic121 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared01.fact110 Shared03.fact204
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact602 : ¬(CompactSpace (sp19)) :=
  propLogic122 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared03.fact196
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact603 : ¬(ParacompactSpace (sp19)) :=
  propLogic125 _ _ _ _ _ Shared01.fact114 Shared03.fact211 Shared03.fact216
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℝ)) (Y :=
    (TopologyByExample.HewittCondensedBernsteinCone)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact604 : T0Space (sp64) :=
  propLogic138 _ _ _ Shared02.fact202 Shared02.fact839 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact605 : T1Space (sp64) :=
  propLogic138 _ _ _ Shared02.fact183 Shared02.fact799 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact606 : ¬(T2Space (sp64)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact607 : ¬(T25Space (sp64)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact608 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact609 : ¬(RegularSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact610 : ¬(CompletelyRegularSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact611 : ¬(NormalSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact612 : ¬(CompletelyNormalSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact613 : ¬(PerfectlyNormalSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

private theorem condition614 : Nonempty TopologyByExample.KirchSpace := by
  have h1326 : Nonempty TopologyByExample.KirchSpace := inferInstance
  exact h1326

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact615 : ¬(PreconnectedSpace (sp64)) :=
  have _h1325 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1327 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact616 : ¬(TopologyByExample.PathPreconnectedSpace (sp64)) :=
  have _h1330 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1331 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact617 : ¬(TopologyByExample.ArcConnectedSpace (sp64)) :=
  propLogic0 _ _ fact616 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact618 : LocallyConnectedSpace (sp64) :=
  propLogic138 _ _ _ Shared02.fact199 Shared02.fact826 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact619 : ¬(LocallyPathConnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact620 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact621 : ¬(TopologyByExample.BiconnectedSpace (sp64)) :=
  propLogic0 _ _ fact615 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact622 : ¬(TopologyByExample.HasDispersionPoint (sp64)) :=
  propLogic8 _ _ _ fact618 fact616 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp64)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact623 : ¬(TopologyByExample.StronglyConnectedSpace (sp64)) :=
  have _h1346 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1347 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact624 : TopologyByExample.TotallyPathDisconnectedSpace (sp64) :=
  propLogic138 _ _ _ Shared02.fact207 Shared02.fact800
    («conditional_rule.sum-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact625 : ¬(TotallyDisconnectedSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact626 : ¬(TotallySeparatedSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact627 : ¬(ZeroDimensionalSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact628 : ¬(TopologyByExample.ScatteredSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact629 : ¬(DiscreteTopology (sp64)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact630 : ¬(TopologicalSpace.MetrizableSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact631 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp64)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact632 : TopologyByExample.CountablyMetacompactSpace (sp64) :=
  propLogic138 _ _ _ Shared02.fact191 Shared01.fact481
    («conditional_rule.sum-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact633 : ¬(CompactSpace (sp64)) :=
  propLogic97 _ _ _ Shared01.fact471 («conditional_rule.sum-compact» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact634 : ¬(ParacompactSpace (sp64)) :=
  propLogic97 _ _ _ Shared01.fact490 («conditional_rule.sum-paracompact» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact635 : T0Space (sp63) :=
  propLogic5 _ _ _ Shared02.fact202 Shared02.fact839 (fun _ _ ↦
    «conditional_rule.product-t0.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact636 : T1Space (sp63) :=
  propLogic5 _ _ _ Shared02.fact183 Shared02.fact799 (fun _ _ ↦
    «conditional_rule.product-t1.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact637 : ¬(T2Space (sp63)) :=
  have _h1376 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1377 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.product-t2» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact638 : ¬(T25Space (sp63)) :=
  have _h1380 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1381 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.product-urysohn» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact639 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp63)) :=
  have _h1384 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1385 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.product-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact640 : ¬(RegularSpace (sp63)) :=
  have _h1388 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1389 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.product-regular» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact641 : ¬(CompletelyRegularSpace (sp63)) :=
  have _h1392 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1393 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.product-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact642 : ¬(NormalSpace (sp63)) :=
  have _h1396 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic28 _ _ Shared02.fact179 («conditional_rule.product-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact643 : ¬(CompletelyNormalSpace (sp63)) :=
  have _h1399 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic28 _ _ Shared02.fact180 («conditional_rule.product-completely-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact644 : ¬(PerfectlyNormalSpace (sp63)) :=
  have _h1402 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic28 _ _ Shared02.fact201 («conditional_rule.product-perfectly-normal-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact645 : PreconnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact189 Shared02.fact820 (fun _ _ ↦
    «conditional_rule.product-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact646 : ¬(TopologyByExample.PathPreconnectedSpace (sp63)) :=
  have _h1407 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1408 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact169 («conditional_rule.product-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact647 : ¬(TopologyByExample.ArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact646 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact648 : LocallyConnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact199 Shared02.fact826 (fun _ _ ↦
    «conditional_rule.product-locally-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact649 : ¬(LocallyPathConnectedSpace (sp63)) :=
  have _h1415 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1416 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.product-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact650 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp63)) :=
  propLogic0 _ _ fact649 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact651 : ¬(TopologyByExample.BiconnectedSpace (sp63)) :=
  propLogic167 _ _ _ Shared02.fact204 Shared02.fact822
    («conditional_rule.biconnected-product-has-subsingleton-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact652 : ¬(TopologyByExample.HasDispersionPoint (sp63)) :=
  propLogic1 _ _ fact651 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp63)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact653 : TopologyByExample.StronglyConnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact177 Shared01.fact494 (fun _ _ ↦
    «conditional_rule.product-strongly-connected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact654 : TopologyByExample.TotallyPathDisconnectedSpace (sp63) :=
  propLogic5 _ _ _ Shared02.fact207 Shared02.fact800 (fun _ _ ↦
    «conditional_rule.product-totally-path-disconnected.forward» (X := (CofiniteTopology ℕ)) (Y :=
    (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact655 : ¬(TotallyDisconnectedSpace (sp63)) :=
  have _h1429 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1430 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.product-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact656 : ¬(TotallySeparatedSpace (sp63)) :=
  have _h1433 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1434 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.product-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact657 : ¬(ZeroDimensionalSpace (sp63)) :=
  have _h1437 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1438 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.product-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact658 : ¬(TopologyByExample.ScatteredSpace (sp63)) :=
  have _h1441 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1442 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.product-scattered» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact659 : ¬(DiscreteTopology (sp63)) :=
  have _h1445 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic28 _ _ Shared02.fact192 («conditional_rule.product-discrete-first-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact660 : ¬(TopologicalSpace.MetrizableSpace (sp63)) :=
  have _h1448 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1449 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.product-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact661 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp63)) :=
  have _h1452 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1453 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.product-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact662 : TopologyByExample.CountablyMetacompactSpace (sp63) :=
  propLogic99 _ _ _ _ _ Shared02.fact172 Shared01.fact481
    («conditional_rule.product-countably-metacompact-compact-factor» (X := (CofiniteTopology ℕ)) (Y
    := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact663 : ¬(CompactSpace (sp63)) :=
  have _h1458 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1459 : Nonempty TopologyByExample.KirchSpace := condition614
  propLogic97 _ _ _ Shared01.fact471 («conditional_rule.product-compact» (X := (CofiniteTopology
    ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact664 : ¬(ParacompactSpace (sp63)) :=
  have _h1462 : Nonempty (CofiniteTopology ℕ) := condition10
  propLogic28 _ _ Shared01.fact490 («conditional_rule.product-paracompact-second-factor» (X :=
    (CofiniteTopology ℕ)) (Y := (TopologyByExample.KirchSpace)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact665 : T0Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact202 Shared01.fact81 («conditional_rule.sum-t0» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact666 : T1Space (sp75) :=
  propLogic138 _ _ _ Shared02.fact183 Shared01.fact67 («conditional_rule.sum-t1» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact667 : ¬(T2Space (sp75)) :=
  propLogic100 _ _ _ Shared02.fact173 («conditional_rule.sum-t2» (X := (CofiniteTopology ℕ)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact668 : ¬(T25Space (sp75)) :=
  propLogic100 _ _ _ Shared02.fact193 («conditional_rule.sum-urysohn» (X := (CofiniteTopology ℕ))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact669 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact194 («conditional_rule.sum-functionally-hausdorff» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact670 : ¬(RegularSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact203 («conditional_rule.sum-regular» (X := (CofiniteTopology ℕ))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact671 : ¬(CompletelyRegularSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact188 («conditional_rule.sum-completely-regular» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact672 : ¬(NormalSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact179 («conditional_rule.sum-normal» (X := (CofiniteTopology ℕ)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact673 : ¬(CompletelyNormalSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact180 («conditional_rule.sum-completely-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact674 : ¬(PerfectlyNormalSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact201 («conditional_rule.sum-perfectly-normal» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition675 : Nonempty ℝ := by
  have h1486 : Nonempty ℝ := TopologyByExample.RealLine.nonempty
  exact h1486

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact676 : ¬(PreconnectedSpace (sp75)) :=
  have _h1485 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1487 : Nonempty ℝ := condition675
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact677 : ¬(TopologyByExample.PathPreconnectedSpace (sp75)) :=
  have _h1490 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1491 : Nonempty ℝ := condition675
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact678 : ¬(TopologyByExample.ArcConnectedSpace (sp75)) :=
  propLogic0 _ _ fact677 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact679 : LocallyConnectedSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact199 Shared01.fact207 («conditional_rule.sum-locally-connected» (X
    := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact680 : ¬(LocallyPathConnectedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact197 («conditional_rule.sum-locally-path-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact681 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact198 («conditional_rule.sum-locally-arc-connected» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact682 : ¬(TopologyByExample.BiconnectedSpace (sp75)) :=
  propLogic0 _ _ fact676 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact683 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp75)) :=
  propLogic97 _ _ _ Shared00.fact962 («conditional_rule.sum-totally-path-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact684 : ¬(TopologyByExample.HasDispersionPoint (sp75)) :=
  propLogic12 _ _ _ fact666 fact683 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp75)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact685 : ¬(TopologyByExample.StronglyConnectedSpace (sp75)) :=
  have _h1508 : Nonempty (CofiniteTopology ℕ) := condition10
  have _h1509 : Nonempty ℝ := condition675
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (CofiniteTopology ℕ)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact686 : ¬(TotallyDisconnectedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact206 («conditional_rule.sum-totally-disconnected» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact687 : ¬(TotallySeparatedSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact208 («conditional_rule.sum-totally-separated» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact688 : ¬(ZeroDimensionalSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact187 («conditional_rule.sum-zero-dimensional» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact689 : ¬(TopologyByExample.ScatteredSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact205 («conditional_rule.sum-scattered» (X := (CofiniteTopology ℕ))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact690 : ¬(DiscreteTopology (sp75)) :=
  propLogic100 _ _ _ Shared02.fact192 («conditional_rule.sum-discrete» (X := (CofiniteTopology ℕ))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact691 : ¬(TopologicalSpace.MetrizableSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact174 («conditional_rule.sum-metrizable» (X := (CofiniteTopology
    ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact692 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp75)) :=
  propLogic100 _ _ _ Shared02.fact175 («conditional_rule.sum-completely-metrizable» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact693 : TopologyByExample.CountablyMetacompactSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact191 Shared01.fact188
    («conditional_rule.sum-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact694 : ¬(CompactSpace (sp75)) :=
  propLogic97 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X := (CofiniteTopology ℕ)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact695 : ParacompactSpace (sp75) :=
  propLogic138 _ _ _ Shared02.fact200 Shared01.fact221 («conditional_rule.sum-paracompact» (X :=
    (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact696 : TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CofiniteNatChain :=
    TopologyByExample.CofiniteNatChain.totallyPathDisconnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact697 : T1Space TopologyByExample.CofiniteNatChain :=
  propLogic3 _ _ fact696 (fun _ ↦ «conditional_rule.totally-path-disconnected-implies-t1» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition698 : Nonempty TopologyByExample.CofiniteNatChain := by
  have h1535 : Nonempty TopologyByExample.CofiniteNatChain := inferInstance
  exact h1535

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact699 : TopologyByExample.HasClosedPoint TopologyByExample.CofiniteNatChain :=
  have _h1536 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic3 _ _ fact697 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact700 : ¬(T0Space (sp47)) :=
  propLogic47 _ _ fact699 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact701 : ¬(T1Space (sp47)) :=
  propLogic1 _ _ fact700 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact702 : ParacompactSpace TopologyByExample.CofiniteNatChain :=
    TopologyByExample.CofiniteNatChain.paracompactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact703 : ParacompactSpace (sp47) :=
  propLogic81 _ _ _ fact699 fact702 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact704 : TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CofiniteNatChain := TopologyByExample.CofiniteNatChain.stronglyConnectedSpace

private theorem fact705 : TopologyByExample.PseudocompactSpace TopologyByExample.CofiniteNatChain :=
  propLogic3 _ _ fact704 (fun _ ↦ «conditional_rule.strongly-connected-implies-pseudocompact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact706 : ¬(CompactSpace TopologyByExample.CofiniteNatChain) :=
    TopologyByExample.CofiniteNatChain.not_compactSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact707 : ¬(CountablyCompactSpace TopologyByExample.CofiniteNatChain) :=
  propLogic7 _ _ _ fact702 fact706 (fun _ _ ↦
    «conditional_rule.paracompact-countably-compact-implies-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

private theorem fact708 : ¬(∀ s : Set TopologyByExample.CofiniteNatChain, s.Infinite → ∃ x, AccPt
    x (𝓟 s)) :=
  propLogic7 _ _ _ fact697 fact707 (fun _ h2 ↦
    «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X :=
    (TopologyByExample.CofiniteNatChain)) (h2 := h2))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact709 : ¬(NormalSpace TopologyByExample.CofiniteNatChain) :=
  propLogic39 _ _ _ fact705 fact708 (fun _ _ ↦
    «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact710 : ¬(NormalSpace (sp47)) :=
  propLogic84 _ _ _ fact699 fact709 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact711 : ¬(T2Space (sp47)) :=
  propLogic27 _ _ _ fact703 fact710 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact712 : ¬(T25Space (sp47)) :=
  propLogic1 _ _ fact711 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact713 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp47)) :=
  propLogic0 _ _ fact712 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact714 : Countable TopologyByExample.CofiniteNatChain :=
    TopologyByExample.CofiniteNatChain.countable

private theorem fact715 : LindelofSpace TopologyByExample.CofiniteNatChain :=
  propLogic4 _ _ fact714 (fun _ ↦ «conditional_rule.countable-implies-lindelof» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact716 : ¬(RegularSpace TopologyByExample.CofiniteNatChain) :=
  propLogic48 _ _ _ fact715 fact709 (fun _ _ ↦ «conditional_rule.regular-lindelof-implies-normal»
    (X := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact717 : ¬(RegularSpace (sp47)) :=
  propLogic84 _ _ _ fact699 fact716 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact718 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CofiniteNatChain :=
  propLogic3 _ _ fact702 (fun _ ↦ «conditional_rule.paracompact-implies-countably-paracompact» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact719 : ¬(CompletelyRegularSpace TopologyByExample.CofiniteNatChain) :=
  propLogic140 _ _ _ _ fact705 fact718 fact707 (fun _ _ _ ↦
    «conditional_rule.pseudocompact-countably-paracompact-countably-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact720 : ¬(CompletelyRegularSpace (sp47)) :=
  propLogic120 _ _ _ fact699 fact719 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact721 : ¬(CompletelyNormalSpace TopologyByExample.CofiniteNatChain) :=
  propLogic0 _ _ fact709 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact722 : ¬(CompletelyNormalSpace (sp47)) :=
  propLogic120 _ _ _ fact699 fact721 («conditional_rule.indiscrete-loop-blowup-completely-normal»
    (X := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact723 : ¬(PerfectlyNormalSpace TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact721 (fun _ ↦ «conditional_rule.perfectly-normal-implies-completely-normal» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact724 : ¬(PerfectlyNormalSpace (sp47)) :=
  propLogic84 _ _ _ fact699 fact723 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact725 : PreconnectedSpace TopologyByExample.CofiniteNatChain :=
  propLogic3 _ _ fact704 (fun _ ↦ «conditional_rule.strongly-connected-implies-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact726 : PreconnectedSpace (sp47) :=
  propLogic61 _ _ _ fact699 fact725 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact727 : ¬(Finite TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact706 (fun _ ↦ «conditional_rule.finite-implies-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact728 : ¬(Subsingleton TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact727 (fun _ ↦ «conditional_rule.subsingleton-implies-finite» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact729 : ¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CofiniteNatChain) :=
  propLogic2 _ _ _ fact696 fact728 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact730 : ¬(TopologyByExample.PathPreconnectedSpace (sp47)) :=
  propLogic84 _ _ _ fact699 fact729 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact731 : ¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CofiniteNatChain) :=
  propLogic12 _ _ _ fact714 fact728 (fun _ _ ↦
    «conditional_rule.countable-arc-connected-implies-subsingleton» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact732 : ¬(TopologyByExample.ArcConnectedSpace (sp47)) :=
  propLogic120 _ _ _ fact699 fact731 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact733 : LocallyConnectedSpace TopologyByExample.CofiniteNatChain :=
    TopologyByExample.CofiniteNatChain.locallyConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact734 : LocallyConnectedSpace (sp47) :=
  propLogic81 _ _ _ fact699 fact733 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact735 : ¬(LocallyPathConnectedSpace TopologyByExample.CofiniteNatChain) :=
  propLogic11 _ _ _ fact725 fact729 (fun _ _ ↦
    «conditional_rule.connected-locally-path-connected-implies-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact736 : ¬(LocallyPathConnectedSpace (sp47)) :=
  propLogic84 _ _ _ fact699 fact735
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact737 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp47)) :=
  propLogic47 _ _ fact699 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact738 : ¬(TopologyByExample.BiconnectedSpace (sp47)) :=
  propLogic24 _ _ fact699 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact739 : ¬(TopologyByExample.HasDispersionPoint (sp47)) :=
  propLogic1 _ _ fact738 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact740 : ¬(TopologyByExample.StronglyConnectedSpace (sp47)) :=
  propLogic47 _ _ fact699 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact741 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp47)) :=
  propLogic47 _ _ fact699 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact742 : ¬(TotallyDisconnectedSpace (sp47)) :=
  propLogic0 _ _ fact741 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact743 : ¬(TotallySeparatedSpace (sp47)) :=
  propLogic1 _ _ fact711 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact744 : ¬(ZeroDimensionalSpace (sp47)) :=
  propLogic47 _ _ fact699 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact745 : ¬(TopologyByExample.ScatteredSpace (sp47)) :=
  propLogic0 _ _ fact700 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact746 : ¬(DiscreteTopology (sp47)) :=
  propLogic0 _ _ fact744 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact747 : ¬(TopologicalSpace.MetrizableSpace (sp47)) :=
  propLogic0 _ _ fact717 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact748 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp47)) :=
  propLogic8 _ _ _ fact734 fact736 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp47)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact749 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CofiniteNatChain :=
  propLogic3 _ _ fact718 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact750 : TopologyByExample.CountablyMetacompactSpace (sp47) :=
  propLogic61 _ _ _ fact699 fact749
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact751 : ¬(CompactSpace (sp47)) :=
  propLogic120 _ _ _ fact699 fact706 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact752 : T0Space (sp58) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact202 Shared01.fact81
    («conditional_rule.wedge-t0» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact753 : T1Space (sp58) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact183 Shared01.fact67
    («conditional_rule.wedge-t1» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact754 : ¬(T2Space (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact173
    («conditional_rule.wedge-t2» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact755 : ¬(T25Space (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact193
    («conditional_rule.wedge-urysohn» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact756 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp58)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact194
    («conditional_rule.wedge-functionally-hausdorff» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact757 : ¬(RegularSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact203
    («conditional_rule.wedge-regular» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact758 : ¬(CompletelyRegularSpace (sp58)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact188
    («conditional_rule.wedge-completely-regular» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact759 : ¬(NormalSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact179
    («conditional_rule.wedge-normal» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact760 : ¬(CompletelyNormalSpace (sp58)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact180
    («conditional_rule.wedge-completely-normal» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact761 : ¬(PerfectlyNormalSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact201
    («conditional_rule.wedge-perfectly-normal» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact762 : PreconnectedSpace (sp58) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact189 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact763 : ¬(TopologyByExample.PathPreconnectedSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact169
    («conditional_rule.wedge-path-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact764 : ¬(TopologyByExample.ArcConnectedSpace (sp58)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact170
    («conditional_rule.wedge-arc-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact765 : LocallyConnectedSpace (sp58) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact199 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact766 : ¬(LocallyPathConnectedSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact197
    («conditional_rule.wedge-locally-path-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact767 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact198
    («conditional_rule.wedge-locally-arc-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact768 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp58)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared00.fact962
    («conditional_rule.wedge-totally-path-disconnected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact769 : ¬(TopologyByExample.BiconnectedSpace (sp58)) :=
  propLogic12 _ _ _ fact753 fact768 (fun _ _ ↦
    «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact770 : ¬(TopologyByExample.HasDispersionPoint (sp58)) :=
  propLogic12 _ _ _ fact753 fact768 (fun _ _ ↦
    «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X := (sp58)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact771 : ¬(TopologyByExample.StronglyConnectedSpace (sp58)) :=
  propLogic125 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared01.fact72
    («conditional_rule.wedge-strongly-connected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact772 : ¬(TotallyDisconnectedSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact206
    («conditional_rule.wedge-totally-disconnected» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact773 : ¬(TotallySeparatedSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact208
    («conditional_rule.wedge-totally-separated» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact774 : ¬(ZeroDimensionalSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact187
    («conditional_rule.wedge-zero-dimensional» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact775 : ¬(TopologyByExample.ScatteredSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact205
    («conditional_rule.wedge-scattered» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact776 : ¬(DiscreteTopology (sp58)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact192
    («conditional_rule.wedge-discrete» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact777 : ¬(TopologicalSpace.MetrizableSpace (sp58)) :=
  propLogic124 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact174
    («conditional_rule.wedge-metrizable» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact778 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp58)) :=
  propLogic150 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact175
    («conditional_rule.wedge-completely-metrizable» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact779 : TopologyByExample.CountablyMetacompactSpace (sp58) :=
  propLogic121 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact191 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact780 : ¬(CompactSpace (sp58)) :=
  propLogic122 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared01.fact37
    («conditional_rule.wedge-compact» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact781 : ParacompactSpace (sp58) :=
  propLogic123 _ _ _ _ _ Shared02.fact195 Shared01.fact68 Shared02.fact200 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (CofiniteTopology ℕ)) (Y := (ℝ)))

private theorem fact782 : TopologyByExample.HasClosedPoint (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-has-closed-point» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact783 : ¬(T0Space (sp17)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact784 : ¬(T1Space (sp17)) :=
  propLogic1 _ _ fact783 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact785 : ParacompactSpace (sp55) :=
  propLogic14 _ _ fact702 («conditional_rule.uniform-cone-paracompact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact786 : ParacompactSpace (sp17) :=
  propLogic45 _ _ _ fact782 fact785 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact787 : ¬(NormalSpace (sp55)) :=
  propLogic32 _ _ fact709 («conditional_rule.uniform-cone-normal-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact788 : ¬(NormalSpace (sp17)) :=
  propLogic46 _ _ _ fact782 fact787 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact789 : ¬(T2Space (sp17)) :=
  propLogic27 _ _ _ fact786 fact788 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact790 : ¬(T25Space (sp17)) :=
  propLogic1 _ _ fact789 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact791 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp17)) :=
  propLogic0 _ _ fact790 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact792 : ¬(RegularSpace (sp55)) :=
  propLogic32 _ _ fact716 («conditional_rule.uniform-cone-regular-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact793 : ¬(RegularSpace (sp17)) :=
  propLogic46 _ _ _ fact782 fact792 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact794 : ¬(CompletelyRegularSpace (sp55)) :=
  propLogic107 _ _ fact719 («conditional_rule.uniform-cone-completely-regular» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact795 : ¬(CompletelyRegularSpace (sp17)) :=
  propLogic44 _ _ _ fact782 fact794 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact796 : ¬(CompletelyNormalSpace (sp55)) :=
  propLogic32 _ _ fact721 («conditional_rule.uniform-cone-completely-normal-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact797 : ¬(CompletelyNormalSpace (sp17)) :=
  propLogic44 _ _ _ fact782 fact796 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact798 : ¬(PerfectlyNormalSpace (sp55)) :=
  propLogic13 _ _ fact723 («conditional_rule.uniform-cone-perfectly-normal» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact799 : ¬(PerfectlyNormalSpace (sp17)) :=
  propLogic46 _ _ _ fact782 fact798 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact800 : TopologyByExample.PathPreconnectedSpace (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-path-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact801 : PreconnectedSpace (sp55) :=
  propLogic3 _ _ fact800 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact802 : PreconnectedSpace (sp17) :=
  propLogic43 _ _ _ fact782 fact801 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact803 : TopologyByExample.PathPreconnectedSpace (sp17) :=
  propLogic45 _ _ _ fact782 fact800 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact804 : ¬(TopologyByExample.ArcConnectedSpace (sp17)) :=
  propLogic24 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact805 : LocallyConnectedSpace (sp55) :=
  propLogic4 _ _ fact733 (fun _ ↦ «conditional_rule.uniform-cone-locally-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact806 : LocallyConnectedSpace (sp17) :=
  propLogic45 _ _ _ fact782 fact805 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact807 : ¬(LocallyPathConnectedSpace (sp55)) :=
  propLogic32 _ _ fact735 («conditional_rule.uniform-cone-locally-path-connected-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact808 : ¬(LocallyPathConnectedSpace (sp17)) :=
  propLogic46 _ _ _ fact782 fact807
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact809 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp17)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact810 : ¬(TopologyByExample.BiconnectedSpace (sp17)) :=
  propLogic24 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact811 : ¬(TopologyByExample.HasDispersionPoint (sp17)) :=
  propLogic1 _ _ fact810 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact812 : ¬(TopologyByExample.StronglyConnectedSpace (sp17)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact813 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp17)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact814 : ¬(TotallyDisconnectedSpace (sp17)) :=
  propLogic0 _ _ fact813 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact815 : ¬(TotallySeparatedSpace (sp17)) :=
  propLogic1 _ _ fact789 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact816 : ¬(ZeroDimensionalSpace (sp17)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact817 : ¬(TopologyByExample.ScatteredSpace (sp17)) :=
  propLogic0 _ _ fact783 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp17)))

private theorem fact818 : ¬(WeaklyLocallyCompactSpace (sp55)) :=
  propLogic107 _ _ fact706 («conditional_rule.uniform-cone-weakly-locally-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact819 : ¬(WeaklyLocallyCompactSpace (sp17)) :=
  propLogic46 _ _ _ fact782 fact818
    («conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact820 : ¬(DiscreteTopology (sp17)) :=
  propLogic0 _ _ fact819 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact821 : ¬(TopologicalSpace.MetrizableSpace (sp17)) :=
  propLogic0 _ _ fact793 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact822 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp17)) :=
  propLogic8 _ _ _ fact806 fact808 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp17)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact823 : TopologyByExample.CountablyMetacompactSpace (sp55) :=
  propLogic105 _ _ fact749 («conditional_rule.uniform-cone-countably-metacompact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact824 : TopologyByExample.CountablyMetacompactSpace (sp17) :=
  propLogic43 _ _ _ fact782 fact823
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact825 : ¬(CompactSpace (sp55)) :=
  propLogic32 _ _ fact706 («conditional_rule.uniform-cone-compact-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact826 : ¬(CompactSpace (sp17)) :=
  propLogic44 _ _ _ fact782 fact825 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact827 : ¬(T0Space (sp16)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact828 : ¬(T1Space (sp16)) :=
  propLogic1 _ _ fact827 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact829 : ParacompactSpace (sp16) :=
  propLogic45 _ _ _ fact782 fact785 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact830 : ¬(NormalSpace (sp16)) :=
  propLogic46 _ _ _ fact782 fact787 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact831 : ¬(T2Space (sp16)) :=
  propLogic27 _ _ _ fact829 fact830 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact832 : ¬(T25Space (sp16)) :=
  propLogic1 _ _ fact831 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact833 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp16)) :=
  propLogic0 _ _ fact832 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact834 : ¬(RegularSpace (sp16)) :=
  propLogic46 _ _ _ fact782 fact792 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact835 : ¬(CompletelyRegularSpace (sp16)) :=
  propLogic44 _ _ _ fact782 fact794 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact836 : ¬(CompletelyNormalSpace (sp16)) :=
  propLogic44 _ _ _ fact782 fact796 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact837 : ¬(PerfectlyNormalSpace (sp16)) :=
  propLogic46 _ _ _ fact782 fact798 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact838 : PreconnectedSpace (sp16) :=
  propLogic43 _ _ _ fact782 fact801 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact839 : TopologyByExample.PathPreconnectedSpace (sp16) :=
  propLogic45 _ _ _ fact782 fact800 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact840 : TopologyByExample.ArcConnectedSpace (sp55) :=
  propLogic25 _ («conditional_rule.uniform-cone-arc-connected-unconditional» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact841 : TopologyByExample.ArcConnectedSpace (sp16) :=
  propLogic43 _ _ _ fact782 fact840 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact842 : LocallyConnectedSpace (sp16) :=
  propLogic45 _ _ _ fact782 fact805 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact843 : ¬(LocallyPathConnectedSpace (sp16)) :=
  propLogic46 _ _ _ fact782 fact807
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact844 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp16)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact845 : ¬(TopologyByExample.BiconnectedSpace (sp16)) :=
  propLogic24 _ _ fact782 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact846 : ¬(TopologyByExample.HasDispersionPoint (sp16)) :=
  propLogic1 _ _ fact845 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact847 : ¬(TopologyByExample.StronglyConnectedSpace (sp16)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact848 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp16)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact849 : ¬(TotallyDisconnectedSpace (sp16)) :=
  propLogic0 _ _ fact848 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact850 : ¬(TotallySeparatedSpace (sp16)) :=
  propLogic1 _ _ fact831 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact851 : ¬(ZeroDimensionalSpace (sp16)) :=
  propLogic47 _ _ fact782 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact852 : ¬(TopologyByExample.ScatteredSpace (sp16)) :=
  propLogic0 _ _ fact827 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp16)))

private theorem fact853 : ¬(WeaklyLocallyCompactSpace (sp16)) :=
  propLogic46 _ _ _ fact782 fact818
    («conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact854 : ¬(DiscreteTopology (sp16)) :=
  propLogic0 _ _ fact853 (fun _ ↦ «conditional_rule.discrete-implies-weakly-locally-compact» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact855 : ¬(TopologicalSpace.MetrizableSpace (sp16)) :=
  propLogic0 _ _ fact834 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact856 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp16)) :=
  propLogic8 _ _ _ fact842 fact843 (fun _ _ ↦
    «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X :=
    (sp16)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact857 : TopologyByExample.CountablyMetacompactSpace (sp16) :=
  propLogic43 _ _ _ fact782 fact823
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact858 : ¬(CompactSpace (sp16)) :=
  propLogic44 _ _ _ fact782 fact825 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact859 : T0Space TopologyByExample.CofiniteNatChain :=
  propLogic3 _ _ fact697 (fun _ ↦ «conditional_rule.t1-implies-t0» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact860 : T0Space (sp55) :=
  propLogic105 _ _ fact859 («conditional_rule.uniform-cone-t0» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact861 : T1Space (sp55) :=
  propLogic105 _ _ fact697 («conditional_rule.uniform-cone-t1» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact862 : ¬(T2Space TopologyByExample.CofiniteNatChain) :=
  propLogic27 _ _ _ fact702 fact709 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal» (X
    := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact863 : ¬(T2Space (sp55)) :=
  propLogic32 _ _ fact862 («conditional_rule.uniform-cone-t2-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact864 : ¬(T25Space TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact862 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact865 : ¬(T25Space (sp55)) :=
  propLogic107 _ _ fact864 («conditional_rule.uniform-cone-urysohn» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact866 : ¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CofiniteNatChain) :=
  propLogic12 _ _ _ fact704 fact728 (fun _ _ ↦
    «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact867 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp55)) :=
  propLogic107 _ _ fact866 («conditional_rule.uniform-cone-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact868 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp55)) :=
  propLogic0 _ _ fact807 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact869 : ¬(TopologyByExample.BiconnectedSpace (sp55)) :=
  have _h1866 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.uniform-cone-not-biconnected» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact870 : ¬(TopologyByExample.HasDispersionPoint (sp55)) :=
  propLogic1 _ _ fact869 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact871 : ¬(TopologyByExample.StronglyConnectedSpace (sp55)) :=
  have _h1871 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.uniform-cone-not-strongly-connected» (X :=
    (TopologyByExample.CofiniteNatChain)))

private theorem fact872 : ¬(Subsingleton (sp55)) :=
  propLogic1 _ _ fact869 (fun _ ↦ «conditional_rule.subsingleton-implies-biconnected» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact873 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp55)) :=
  propLogic48 _ _ _ fact800 fact872 (fun _ _ ↦
    «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact874 : ¬(TopologicalSpace.MetrizableSpace TopologyByExample.CofiniteNatChain) :=
  propLogic0 _ _ fact862 (fun _ ↦ «conditional_rule.metrizable-implies-t2» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact875 : ¬(TopologicalSpace.MetrizableSpace (sp55)) :=
  propLogic32 _ _ fact874 («conditional_rule.uniform-cone-metrizable-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact876 : ¬(DiscreteTopology (sp55)) :=
  propLogic0 _ _ fact875 (fun _ ↦ «conditional_rule.discrete-implies-metrizable» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact877 : ¬(TotallyDisconnectedSpace (sp55)) :=
  propLogic9 _ _ _ fact801 fact876 (fun _ _ ↦
    «conditional_rule.connected-totally-disconnected-implies-discrete» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact878 : ¬(TotallySeparatedSpace (sp55)) :=
  propLogic1 _ _ fact863 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp55)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact879 : ¬(ZeroDimensionalSpace (sp55)) :=
  have _h1888 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.uniform-cone-not-zero-dimensional» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact880 : ¬(TopologyByExample.ScatteredSpace (sp55)) :=
  have _h1891 : Nonempty TopologyByExample.CofiniteNatChain := condition698
  propLogic22 _ («conditional_rule.uniform-cone-not-scattered» (X :=
    (TopologyByExample.CofiniteNatChain)))

private theorem fact881 : ¬(IndiscreteTopology TopologyByExample.CofiniteNatChain) :=
  propLogic1 _ _ fact706 (fun _ ↦ «conditional_rule.indiscrete-implies-compact» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact882 : ¬(ZeroDimensionalSpace TopologyByExample.CofiniteNatChain) :=
  propLogic9 _ _ _ fact725 fact881 (fun _ _ ↦
    «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact883 : ¬(DiscreteTopology TopologyByExample.CofiniteNatChain) :=
  propLogic0 _ _ fact882 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact884 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CofiniteNatChain) :=
  propLogic197 _ _ _ _ fact733 fact696 fact883 (fun _ _ _ ↦
    «conditional_rule.discrete-of-locally-connected-completely-metrizable-totally-path-disconnected»
    (X := (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact885 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp55)) :=
  propLogic32 _ _ fact884 («conditional_rule.uniform-cone-completely-metrizable-reflection» (X :=
    (TopologyByExample.CofiniteNatChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact886 : T2Space TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.t2Space

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact887 : T1Space TopologyByExample.CompactUncountableStar :=
  propLogic3 _ _ fact886 (fun _ ↦ «conditional_rule.t2-implies-t1» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem condition888 : Nonempty TopologyByExample.CompactUncountableStar := by
  have h1908 : Nonempty TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.nonempty
  exact h1908

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact889 : TopologyByExample.HasClosedPoint
    TopologyByExample.CompactUncountableStar :=
  have _h1909 : Nonempty TopologyByExample.CompactUncountableStar := condition888
  propLogic3 _ _ fact887 (fun _ ↦ «conditional_rule.t1-nonempty-implies-has-closed-point» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact890 : ¬(T0Space (sp40)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact891 : ¬(T0Space (sp30)) :=
  propLogic93 _ _ _ fact890 («conditional_rule.sum-t0» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact892 : ¬(T1Space (sp40)) :=
  propLogic1 _ _ fact890 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact893 : ¬(T1Space (sp30)) :=
  propLogic93 _ _ _ fact892 («conditional_rule.sum-t1» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact894 : TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.locallyArcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact895 : LocallyPathConnectedSpace TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact894 (fun _ ↦
    «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact896 : LocallyPathConnectedSpace (sp40) :=
  propLogic81 _ _ _ fact889 fact895
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact897 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp40)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact898 : ¬(T2Space (sp40)) :=
  propLogic10 _ _ _ fact896 fact897 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact899 : ¬(T2Space (sp30)) :=
  propLogic93 _ _ _ fact898 («conditional_rule.sum-t2» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact900 : ¬(T25Space (sp40)) :=
  propLogic1 _ _ fact898 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact901 : ¬(T25Space (sp30)) :=
  propLogic93 _ _ _ fact900 («conditional_rule.sum-urysohn» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact902 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp40)) :=
  propLogic0 _ _ fact900 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact903 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp30)) :=
  propLogic93 _ _ _ fact902 («conditional_rule.sum-functionally-hausdorff» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact904 : CompactSpace TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.compactSpace

private theorem fact905 : WeaklyLocallyCompactSpace TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact904 (fun _ ↦ «conditional_rule.compact-implies-weakly-locally-compact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact906 : RegularSpace TopologyByExample.CompactUncountableStar :=
  propLogic5 _ _ _ fact886 fact905 (fun _ _ ↦
    «conditional_rule.t2-weakly-locally-compact-implies-regular» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact907 : RegularSpace (sp40) :=
  propLogic81 _ _ _ fact889 fact906 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact908 : RegularSpace (sp30) :=
  propLogic137 _ _ _ Shared03.fact820 fact907 («conditional_rule.sum-regular» (X := (ℝ)) (Y :=
    (sp40)))

private theorem fact909 : TopologyByExample.RealcompactSpace
    TopologyByExample.CompactUncountableStar :=
  propLogic6 _ _ _ fact904 fact886 (fun _ _ ↦
    «conditional_rule.compact-hausdorff-implies-realcompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact910 : CompletelyRegularSpace TopologyByExample.CompactUncountableStar :=
  propLogic3 _ _ fact909 (fun _ ↦ «conditional_rule.realcompact-implies-completely-regular» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact911 : CompletelyRegularSpace (sp40) :=
  propLogic61 _ _ _ fact889 fact910 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact912 : CompletelyRegularSpace (sp30) :=
  propLogic137 _ _ _ Shared03.fact819 fact911 («conditional_rule.sum-completely-regular» (X := (ℝ))
    (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact913 : CompletelyNormalSpace TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.completelyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact914 : NormalSpace TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact913 (fun _ ↦ «conditional_rule.completely-normal-implies-normal» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact915 : NormalSpace (sp40) :=
  propLogic81 _ _ _ fact889 fact914 («conditional_rule.indiscrete-loop-blowup-normal» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact916 : NormalSpace (sp30) :=
  propLogic137 _ _ _ Shared01.fact216 fact915 («conditional_rule.sum-normal» (X := (ℝ)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact917 : CompletelyNormalSpace (sp40) :=
  propLogic61 _ _ _ fact889 fact913 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact918 : CompletelyNormalSpace (sp30) :=
  propLogic137 _ _ _ Shared01.fact178 fact917 («conditional_rule.sum-completely-normal» (X := (ℝ))
    (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact919 : ¬(PerfectlyNormalSpace TopologyByExample.CompactUncountableStar) :=
    TopologyByExample.CompactUncountableStar.not_perfectlyNormalSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact920 : ¬(PerfectlyNormalSpace (sp40)) :=
  propLogic84 _ _ _ fact889 fact919 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact921 : ¬(PerfectlyNormalSpace (sp30)) :=
  propLogic93 _ _ _ fact920 («conditional_rule.sum-perfectly-normal» (X := (ℝ)) (Y := (sp40)))

private theorem condition922 : Nonempty (sp40) := by
  have h1967 : Nonempty (sp40) := inferInstance
  exact h1967

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact923 : ¬(PreconnectedSpace (sp30)) :=
  have _h1966 : Nonempty ℝ := condition675
  have _h1968 : Nonempty (sp40) := condition922
  propLogic22 _ («conditional_rule.sum-not-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact924 : ¬(TopologyByExample.PathPreconnectedSpace (sp30)) :=
  have _h1971 : Nonempty ℝ := condition675
  have _h1972 : Nonempty (sp40) := condition922
  propLogic22 _ («conditional_rule.sum-not-path-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact925 : ¬(TopologyByExample.ArcConnectedSpace (sp30)) :=
  propLogic0 _ _ fact924 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact926 : LocallyConnectedSpace TopologyByExample.CompactUncountableStar :=
  propLogic3 _ _ fact895 (fun _ ↦
    «conditional_rule.locally-path-connected-implies-locally-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact927 : LocallyConnectedSpace (sp40) :=
  propLogic81 _ _ _ fact889 fact926 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact928 : LocallyConnectedSpace (sp30) :=
  propLogic137 _ _ _ Shared01.fact207 fact927 («conditional_rule.sum-locally-connected» (X := (ℝ))
    (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact929 : LocallyPathConnectedSpace (sp30) :=
  propLogic137 _ _ _ Shared01.fact206 fact896 («conditional_rule.sum-locally-path-connected» (X :=
    (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact930 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp30)) :=
  propLogic93 _ _ _ fact897 («conditional_rule.sum-locally-arc-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact931 : ¬(TopologyByExample.BiconnectedSpace (sp30)) :=
  propLogic0 _ _ fact923 (fun _ ↦ «conditional_rule.biconnected-implies-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact932 : ¬(TopologyByExample.HasDispersionPoint (sp30)) :=
  propLogic8 _ _ _ fact928 fact924 (fun _ _ ↦
    «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X := (sp30)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact933 : ¬(TopologyByExample.StronglyConnectedSpace (sp30)) :=
  have _h1991 : Nonempty ℝ := condition675
  have _h1992 : Nonempty (sp40) := condition922
  propLogic22 _ («conditional_rule.sum-not-strongly-connected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact934 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp40)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact935 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp30)) :=
  propLogic93 _ _ _ fact934 («conditional_rule.sum-totally-path-disconnected» (X := (ℝ)) (Y :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact936 : ¬(TotallyDisconnectedSpace (sp40)) :=
  propLogic0 _ _ fact934 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact937 : ¬(TotallyDisconnectedSpace (sp30)) :=
  propLogic93 _ _ _ fact936 («conditional_rule.sum-totally-disconnected» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact938 : ¬(TotallySeparatedSpace (sp40)) :=
  propLogic1 _ _ fact898 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact939 : ¬(TotallySeparatedSpace (sp30)) :=
  propLogic93 _ _ _ fact938 («conditional_rule.sum-totally-separated» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact940 : ¬(ZeroDimensionalSpace (sp40)) :=
  propLogic47 _ _ fact889 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact941 : ¬(ZeroDimensionalSpace (sp30)) :=
  propLogic93 _ _ _ fact940 («conditional_rule.sum-zero-dimensional» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact942 : ¬(TopologyByExample.ScatteredSpace (sp40)) :=
  propLogic0 _ _ fact890 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact943 : ¬(TopologyByExample.ScatteredSpace (sp30)) :=
  propLogic93 _ _ _ fact942 («conditional_rule.sum-scattered» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact944 : ¬(DiscreteTopology (sp40)) :=
  propLogic0 _ _ fact940 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact945 : ¬(DiscreteTopology (sp30)) :=
  propLogic93 _ _ _ fact944 («conditional_rule.sum-discrete» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact946 : ¬(TopologicalSpace.MetrizableSpace (sp40)) :=
  propLogic0 _ _ fact920 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact947 : ¬(TopologicalSpace.MetrizableSpace (sp30)) :=
  propLogic93 _ _ _ fact946 («conditional_rule.sum-metrizable» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact948 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp40)) :=
  propLogic0 _ _ fact946 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact949 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp30)) :=
  propLogic93 _ _ _ fact948 («conditional_rule.sum-completely-metrizable» (X := (ℝ)) (Y := (sp40)))

private theorem fact950 : CountablyCompactSpace TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact904 (fun _ ↦ «conditional_rule.compact-implies-countably-compact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact951 : TopologyByExample.CountablyParacompactSpace
    TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact950 (fun _ ↦
    «conditional_rule.countably-compact-implies-countably-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact952 : TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactUncountableStar :=
  propLogic3 _ _ fact951 (fun _ ↦
    «conditional_rule.countably-paracompact-implies-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact953 : TopologyByExample.CountablyMetacompactSpace (sp40) :=
  propLogic61 _ _ _ fact889 fact952
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact954 : TopologyByExample.CountablyMetacompactSpace (sp30) :=
  propLogic137 _ _ _ Shared01.fact188 fact953 («conditional_rule.sum-countably-metacompact» (X :=
    (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact955 : ¬(CompactSpace (sp30)) :=
  propLogic68 _ _ _ Shared01.fact37 («conditional_rule.sum-compact» (X := (ℝ)) (Y := (sp40)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact956 : ParacompactSpace TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact904 (fun _ ↦ «conditional_rule.compact-implies-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact957 : ParacompactSpace (sp40) :=
  propLogic81 _ _ _ fact889 fact956 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact958 : ParacompactSpace (sp30) :=
  propLogic137 _ _ _ Shared01.fact221 fact957 («conditional_rule.sum-paracompact» (X := (ℝ)) (Y :=
    (sp40)))

private theorem fact959 : TopologyByExample.HasClosedPoint (sp39) :=
  propLogic25 _ («conditional_rule.wedge-has-closed-point» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact960 : ¬(T0Space (sp11)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact961 : ¬(T1Space (sp11)) :=
  propLogic1 _ _ fact960 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact962 : TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUncountableStar :=
    TopologyByExample.CompactUncountableStar.arcConnectedSpace

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact963 : TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUncountableStar :=
  propLogic4 _ _ fact962 (fun _ ↦ «conditional_rule.arc-connected-implies-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact964 : TopologyByExample.PathPreconnectedSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact963 Shared01.fact181
    («conditional_rule.wedge-path-connected» (X := (TopologyByExample.CompactUncountableStar)) (Y
    := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact965 : TopologyByExample.PathPreconnectedSpace (sp11) :=
  propLogic81 _ _ _ fact959 fact964 («conditional_rule.indiscrete-tail-blowup-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact966 : ¬(TopologyByExample.ArcConnectedSpace (sp11)) :=
  propLogic24 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact967 : ¬(T2Space (sp11)) :=
  propLogic10 _ _ _ fact965 fact966 (fun _ _ ↦
    «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact968 : ¬(T25Space (sp11)) :=
  propLogic1 _ _ fact967 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact969 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp11)) :=
  propLogic0 _ _ fact968 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact970 : RegularSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact906 Shared03.fact820
    («conditional_rule.wedge-regular» (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact971 : RegularSpace (sp11) :=
  propLogic81 _ _ _ fact959 fact970 («conditional_rule.indiscrete-tail-blowup-regular» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact972 : CompletelyRegularSpace (sp39) :=
  propLogic70 _ _ _ _ _ fact889 Shared01.fact68 fact910 Shared03.fact819
    («conditional_rule.wedge-completely-regular» (X := (TopologyByExample.CompactUncountableStar))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact973 : CompletelyRegularSpace (sp11) :=
  propLogic61 _ _ _ fact959 fact972 («conditional_rule.indiscrete-tail-blowup-completely-regular»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact974 : NormalSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact914 Shared01.fact216
    («conditional_rule.wedge-normal» (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact975 : NormalSpace (sp11) :=
  propLogic81 _ _ _ fact959 fact974 («conditional_rule.indiscrete-tail-blowup-normal» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact976 : CompletelyNormalSpace (sp39) :=
  propLogic70 _ _ _ _ _ fact889 Shared01.fact68 fact913 Shared01.fact178
    («conditional_rule.wedge-completely-normal» (X := (TopologyByExample.CompactUncountableStar))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact977 : CompletelyNormalSpace (sp11) :=
  propLogic61 _ _ _ fact959 fact976 («conditional_rule.indiscrete-tail-blowup-completely-normal» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact978 : ¬(PerfectlyNormalSpace (sp39)) :=
  propLogic73 _ _ _ _ _ fact889 Shared01.fact68 fact919 («conditional_rule.wedge-perfectly-normal»
    (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact979 : ¬(PerfectlyNormalSpace (sp11)) :=
  propLogic84 _ _ _ fact959 fact978 («conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact980 : PreconnectedSpace TopologyByExample.CompactUncountableStar :=
  propLogic3 _ _ fact963 (fun _ ↦ «conditional_rule.path-connected-implies-connected» (X :=
    (TopologyByExample.CompactUncountableStar)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact981 : PreconnectedSpace (sp39) :=
  propLogic70 _ _ _ _ _ fact889 Shared01.fact68 fact980 Shared01.fact182
    («conditional_rule.wedge-connected» (X := (TopologyByExample.CompactUncountableStar)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact982 : PreconnectedSpace (sp11) :=
  propLogic61 _ _ _ fact959 fact981 («conditional_rule.indiscrete-tail-blowup-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact983 : LocallyConnectedSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact926 Shared01.fact207
    («conditional_rule.wedge-locally-connected» (X := (TopologyByExample.CompactUncountableStar))
    (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact984 : LocallyConnectedSpace (sp11) :=
  propLogic81 _ _ _ fact959 fact983 («conditional_rule.indiscrete-tail-blowup-locally-connected» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact985 : LocallyPathConnectedSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact895 Shared01.fact206
    («conditional_rule.wedge-locally-path-connected» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact986 : LocallyPathConnectedSpace (sp11) :=
  propLogic81 _ _ _ fact959 fact985
    («conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact987 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp11)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact988 : ¬(TopologyByExample.BiconnectedSpace (sp11)) :=
  propLogic24 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-biconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact989 : ¬(TopologyByExample.HasDispersionPoint (sp11)) :=
  propLogic1 _ _ fact988 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact990 : ¬(TopologyByExample.StronglyConnectedSpace (sp11)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact991 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp11)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact992 : ¬(TotallyDisconnectedSpace (sp11)) :=
  propLogic0 _ _ fact991 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact993 : ¬(TotallySeparatedSpace (sp11)) :=
  propLogic1 _ _ fact967 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact994 : ¬(ZeroDimensionalSpace (sp11)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact995 : ¬(TopologyByExample.ScatteredSpace (sp11)) :=
  propLogic0 _ _ fact960 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact996 : ¬(DiscreteTopology (sp11)) :=
  propLogic0 _ _ fact994 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact997 : ¬(TopologicalSpace.MetrizableSpace (sp11)) :=
  propLogic0 _ _ fact979 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact998 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp11)) :=
  propLogic0 _ _ fact997 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X :=
    (sp11)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact999 : TopologyByExample.CountablyMetacompactSpace (sp39) :=
  propLogic70 _ _ _ _ _ fact889 Shared01.fact68 fact952 Shared01.fact188
    («conditional_rule.wedge-countably-metacompact» (X :=
    (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1000 : TopologyByExample.CountablyMetacompactSpace (sp11) :=
  propLogic61 _ _ _ fact959 fact999
    («conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1001 : ¬(CompactSpace (sp39)) :=
  propLogic71 _ _ _ _ _ fact889 Shared01.fact68 Shared01.fact37 («conditional_rule.wedge-compact»
    (X := (TopologyByExample.CompactUncountableStar)) (Y := (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1002 : ¬(CompactSpace (sp11)) :=
  propLogic120 _ _ _ fact959 fact1001 («conditional_rule.indiscrete-tail-blowup-compact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1003 : ParacompactSpace (sp39) :=
  propLogic72 _ _ _ _ _ fact889 Shared01.fact68 fact956 Shared01.fact221
    («conditional_rule.wedge-paracompact» (X := (TopologyByExample.CompactUncountableStar)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1004 : ParacompactSpace (sp11) :=
  propLogic81 _ _ _ fact959 fact1003 («conditional_rule.indiscrete-tail-blowup-paracompact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1005 : ¬(T0Space (sp44)) :=
  propLogic47 _ _ Shared03.fact67 («conditional_rule.indiscrete-loop-blowup-not-t0» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1006 : ¬(T1Space (sp44)) :=
  propLogic1 _ _ fact1005 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1007 : ParacompactSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact67 Shared03.fact45
    («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1008 : ¬(NormalSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact67 Shared03.fact51
    («conditional_rule.indiscrete-loop-blowup-normal» (X := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1009 : ¬(T2Space (sp44)) :=
  propLogic27 _ _ _ fact1007 fact1008 (fun _ _ ↦ «conditional_rule.paracompact-t2-implies-normal»
    (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1010 : ¬(T25Space (sp44)) :=
  propLogic1 _ _ fact1009 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1011 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp44)) :=
  propLogic0 _ _ fact1010 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1012 : ¬(RegularSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact67 Shared03.fact77
    («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1013 : ¬(CompletelyRegularSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact67 Shared03.fact57
    («conditional_rule.indiscrete-loop-blowup-completely-regular» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1014 : ¬(CompletelyNormalSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact67 Shared03.fact55
    («conditional_rule.indiscrete-loop-blowup-completely-normal» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1015 : ¬(PerfectlyNormalSpace (sp44)) :=
  propLogic84 _ _ _ Shared03.fact67 Shared03.fact76
    («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1016 : PreconnectedSpace (sp44) :=
  propLogic61 _ _ _ Shared03.fact67 Shared03.fact58
    («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1017 : TopologyByExample.PathPreconnectedSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact67 Shared03.fact68
    («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1018 : TopologyByExample.ArcConnectedSpace (sp44) :=
  propLogic61 _ _ _ Shared03.fact67 Shared03.fact43
    («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1019 : LocallyConnectedSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact67 Shared03.fact75
    («conditional_rule.indiscrete-loop-blowup-locally-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1020 : LocallyPathConnectedSpace (sp44) :=
  propLogic81 _ _ _ Shared03.fact67 Shared03.fact74
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1021 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact67
    («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1022 : ¬(TopologyByExample.BiconnectedSpace (sp44)) :=
  propLogic24 _ _ Shared03.fact67 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1023 : ¬(TopologyByExample.HasDispersionPoint (sp44)) :=
  propLogic1 _ _ fact1022 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1024 : ¬(TopologyByExample.StronglyConnectedSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact67 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected»
    (X := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1025 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact67
    («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1026 : ¬(TotallyDisconnectedSpace (sp44)) :=
  propLogic0 _ _ fact1025 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1027 : ¬(TotallySeparatedSpace (sp44)) :=
  propLogic1 _ _ fact1009 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1028 : ¬(ZeroDimensionalSpace (sp44)) :=
  propLogic47 _ _ Shared03.fact67 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional»
    (X := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1029 : ¬(TopologyByExample.ScatteredSpace (sp44)) :=
  propLogic0 _ _ fact1005 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1030 : ¬(DiscreteTopology (sp44)) :=
  propLogic0 _ _ fact1028 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1031 : ¬(TopologicalSpace.MetrizableSpace (sp44)) :=
  propLogic0 _ _ fact1012 (fun _ ↦ «conditional_rule.metrizable-implies-regular» (X := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1032 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp44)) :=
  propLogic0 _ _ fact1031 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp44)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1033 : TopologyByExample.CountablyMetacompactSpace (sp44) :=
  propLogic61 _ _ _ Shared03.fact67 Shared03.fact59
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1034 : ¬(CompactSpace (sp44)) :=
  propLogic120 _ _ _ Shared03.fact67 Shared03.fact44
    («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1035 : ¬(T0Space (sp10)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-loop-blowup-not-t0» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1036 : ¬(T1Space (sp10)) :=
  propLogic1 _ _ fact1035 (fun _ ↦ «conditional_rule.t1-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1037 : LocallyPathConnectedSpace (sp10) :=
  propLogic81 _ _ _ fact959 fact985
    («conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1038 : ¬(TopologyByExample.LocallyArcConnectedSpace (sp10)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1039 : ¬(T2Space (sp10)) :=
  propLogic10 _ _ _ fact1037 fact1038 (fun _ _ ↦
    «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1040 : ¬(T25Space (sp10)) :=
  propLogic1 _ _ fact1039 (fun _ ↦ «conditional_rule.urysohn-implies-t2» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1041 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp10)) :=
  propLogic0 _ _ fact1040 (fun _ ↦ «conditional_rule.functionally-hausdorff-implies-urysohn» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1042 : RegularSpace (sp10) :=
  propLogic81 _ _ _ fact959 fact970 («conditional_rule.indiscrete-loop-blowup-regular» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1043 : CompletelyRegularSpace (sp10) :=
  propLogic61 _ _ _ fact959 fact972 («conditional_rule.indiscrete-loop-blowup-completely-regular»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1044 : NormalSpace (sp10) :=
  propLogic81 _ _ _ fact959 fact974 («conditional_rule.indiscrete-loop-blowup-normal» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1045 : CompletelyNormalSpace (sp10) :=
  propLogic61 _ _ _ fact959 fact976 («conditional_rule.indiscrete-loop-blowup-completely-normal» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1046 : ¬(PerfectlyNormalSpace (sp10)) :=
  propLogic84 _ _ _ fact959 fact978 («conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1047 : PreconnectedSpace (sp10) :=
  propLogic61 _ _ _ fact959 fact981 («conditional_rule.indiscrete-loop-blowup-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1048 : TopologyByExample.PathPreconnectedSpace (sp10) :=
  propLogic81 _ _ _ fact959 fact964 («conditional_rule.indiscrete-loop-blowup-path-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1049 : TopologyByExample.ArcConnectedSpace (sp39) :=
  propLogic70 _ _ _ _ _ fact889 Shared01.fact68 fact962 Shared01.fact78
    («conditional_rule.wedge-arc-connected» (X := (TopologyByExample.CompactUncountableStar)) (Y :=
    (ℝ)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1050 : TopologyByExample.ArcConnectedSpace (sp10) :=
  propLogic61 _ _ _ fact959 fact1049 («conditional_rule.indiscrete-loop-blowup-arc-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1051 : LocallyConnectedSpace (sp10) :=
  propLogic81 _ _ _ fact959 fact983 («conditional_rule.indiscrete-loop-blowup-locally-connected» (X
    := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1052 : ¬(TopologyByExample.BiconnectedSpace (sp10)) :=
  propLogic24 _ _ fact959 («conditional_rule.indiscrete-loop-blowup-not-biconnected» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1053 : ¬(TopologyByExample.HasDispersionPoint (sp10)) :=
  propLogic1 _ _ fact1052 (fun _ ↦ «conditional_rule.dispersion-point-implies-biconnected» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1054 : ¬(TopologyByExample.StronglyConnectedSpace (sp10)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1055 : ¬(TopologyByExample.TotallyPathDisconnectedSpace (sp10)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected»
    (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1056 : ¬(TotallyDisconnectedSpace (sp10)) :=
  propLogic0 _ _ fact1055 (fun _ ↦
    «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1057 : ¬(TotallySeparatedSpace (sp10)) :=
  propLogic1 _ _ fact1039 (fun _ ↦ «conditional_rule.totally-separated-implies-t2» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1058 : ¬(ZeroDimensionalSpace (sp10)) :=
  propLogic47 _ _ fact959 («conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1059 : ¬(TopologyByExample.ScatteredSpace (sp10)) :=
  propLogic0 _ _ fact1035 (fun _ ↦ «conditional_rule.scattered-implies-t0» (X := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1060 : ¬(DiscreteTopology (sp10)) :=
  propLogic0 _ _ fact1058 (fun _ ↦ «conditional_rule.discrete-implies-zero-dimensional» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1061 : ¬(TopologicalSpace.MetrizableSpace (sp10)) :=
  propLogic0 _ _ fact1046 (fun _ ↦ «conditional_rule.metrizable-implies-perfectly-normal» (X :=
    (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1062 : ¬(TopologicalSpace.IsCompletelyMetrizableSpace (sp10)) :=
  propLogic0 _ _ fact1061 (fun _ ↦ «conditional_rule.completely-metrizable-implies-metrizable» (X
    := (sp10)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1063 : TopologyByExample.CountablyMetacompactSpace (sp10) :=
  propLogic61 _ _ _ fact959 fact999
    («conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X := (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1064 : ¬(CompactSpace (sp10)) :=
  propLogic120 _ _ _ fact959 fact1001 («conditional_rule.indiscrete-loop-blowup-compact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1065 : ParacompactSpace (sp10) :=
  propLogic81 _ _ _ fact959 fact1003 («conditional_rule.indiscrete-loop-blowup-paracompact» (X :=
    (sp39)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1066 : T0Space (sp42) :=
  propLogic178 _ _ Shared03.fact79 Shared03.fact79 («conditional_rule.sum-t0» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1067 : T1Space (sp42) :=
  propLogic178 _ _ Shared03.fact48 Shared03.fact48 («conditional_rule.sum-t1» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1068 : ¬(T2Space (sp42)) :=
  propLogic179 _ _ Shared03.fact52 («conditional_rule.sum-t2» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1069 : ¬(T25Space (sp42)) :=
  propLogic179 _ _ Shared03.fact83 («conditional_rule.sum-urysohn» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1070 : ¬(TopologyByExample.FunctionallyHausdorffSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact65 («conditional_rule.sum-functionally-hausdorff» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

/-- A local fact about the witness spaces used in the witness certificates. -/
theorem fact1071 : ¬(RegularSpace (sp42)) :=
  propLogic179 _ _ Shared03.fact77 («conditional_rule.sum-regular» (X :=
    (TopologyByExample.CofiniteRealChain)) (Y := (TopologyByExample.CofiniteRealChain)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02
